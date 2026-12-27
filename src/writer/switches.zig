//! A switch whose resistance goes smoothly from one level to the other
//! (`smooth` in the grammar it was read with), for a target whose switch
//! jumps, or that has none: a resistor whose value follows the control,
//!
//!     roff * (ron / roff) ^ (3 t^2 - 2 t^3), t from 0 at `off` to 1 at `on`,
//!
//! which is what such a switch computes. SPICE's switch between the same
//! levels has another value everywhere between them, and remembers.

const std = @import("std");
const grammar = @import("grammar");
const schema = @import("schema");
const dialects = @import("dialects");
const ir = @import("ir");
const expr = @import("expr");
const Allocator = std.mem.Allocator;
const assert = std.debug.assert;
const Grammar = grammar.Grammar;
const Stmt = ir.Stmt;

/// A block's statements and those of the blocks around it: where a switch
/// finds its card.
const Scope = struct { stmts: []const Stmt, outer: ?*const Scope };

const Pass = struct {
    a: Allocator,
    g: *const Grammar,
    dialect: []const u8,
    report: *ir.Report,
    /// The cards whose switches became resistors, and those some switch
    /// still names.
    said: std.AutoHashMapUnmanaged(*const Stmt, void) = .empty,
    kept: std.AutoHashMapUnmanaged(*const Stmt, void) = .empty,

    /// The dialect `st` was read in.
    fn sourceOf(p: *const Pass, st: *const Stmt) []const u8 {
        return if (st.dialect != 0) dialects.nameOf(st.dialect) else p.dialect;
    }

    /// The `smooth` line for `family` of the dialect `st` was read in.
    fn lineOf(p: *const Pass, st: *const Stmt, family: []const u8) ?*const grammar.Smooth {
        return smoothIn(dialects.find(p.sourceOf(st)) orelse return null, family);
    }
};

/// Whether `st` or what it holds is a switch or a switch's card, which the
/// pass looks at with all the others.
// Recursion: bounded by the nesting of blocks, ir.max_depth
pub fn holds(g: *const Grammar, st: *const Stmt) bool {
    if (g.smooths.len > 0) return false;
    if (st.kind == .vswitch or st.kind == .cswitch) return true;
    for (st.body) |*s| if (holds(g, s)) return true;
    return false;
}

/// The statements of `nl` with each smooth switch a resistor, and without
/// the cards only those named. A card that stays is said: its switches are
/// in another file, or its value is a parameter of another scope.
pub fn asResistors(
    a: Allocator,
    g: *const Grammar,
    nl: *const ir.Netlist,
    report: *ir.Report,
) Allocator.Error![]Stmt {
    // A netlist that is no simulation deck (CDL) has no formulas.
    if (g.smooths.len > 0 or !calls(g, "v")) return nl.stmts;
    var p: Pass = .{ .a = a, .g = g, .dialect = nl.dialect, .report = report };
    const top: Scope = .{ .stmts = nl.stmts, .outer = null };
    if (!wanted(&p, nl.stmts)) return nl.stmts;
    const resisted = try devices(&p, &top);
    return cards(&p, resisted, nl.stmts);
}

// ---- private ----

fn smoothIn(g: *const Grammar, family: []const u8) ?*const grammar.Smooth {
    for (g.smooths) |*s| if (std.mem.eql(u8, s.family, family)) return s;
    return null;
}

/// Whether an expression of `g` may call `name`.
fn calls(g: *const Grammar, name: []const u8) bool {
    for (g.functions) |f| if (std.mem.eql(u8, f.canon, name)) return true;
    return false;
}

/// Is there a card of a smooth switch in `stmts`?
// Recursion: bounded by the nesting of blocks, ir.max_depth
fn wanted(p: *const Pass, stmts: []const Stmt) bool {
    for (stmts) |*st| {
        if (st.kind == .model and st.get("family") == .atom and
            p.lineOf(st, st.get("family").atom) != null) return true;
        if (wanted(p, st.body)) return true;
    }
    return false;
}

/// The statements of `sc` with its switches written as resistors.
// Recursion: bounded by the nesting of blocks, ir.max_depth
fn devices(p: *Pass, sc: *const Scope) Allocator.Error![]Stmt {
    const out = try p.a.dupe(Stmt, sc.stmts);
    for (out, sc.stmts) |*to, *st| {
        if (st.body.len > 0) {
            const inner: Scope = .{ .stmts = st.body, .outer = sc };
            to.body = try devices(p, &inner);
        }
        if (st.kind != .vswitch and st.kind != .cswitch) continue;
        if (try resistor(p, sc, st)) |r| to.* = r;
    }
    return out;
}

/// `st`, a switch, as a resistor. Null: its card is of a switch that jumps,
/// or is not here, or says what it has to in names of another scope.
fn resistor(p: *Pass, sc: *const Scope, st: *const Stmt) Allocator.Error!?Stmt {
    if (st.get("master") != .atom or st.get("name") != .atom) return null;
    const card, const own = cardOf(sc, st.get("master").atom) orelse return null;
    const line = p.lineOf(card, card.get("family").atom) orelse return null;
    const text = (try formula(p, line, card, st, own)) orelse {
        try p.kept.put(p.a, card, {});
        return null;
    };
    try p.said.put(p.a, card, {});
    var out = try ir.newStmt(p.a, .resistor, st.line);
    out.dialect = st.dialect;
    out.tail = st.tail;
    try out.set(p.a, schema.slot(.resistor, "name"), .{ .atom = try nameOf(p.a, sc, st) });
    inline for (.{ "pos", "neg" }) |slot|
        try out.set(p.a, schema.slot(.resistor, slot), st.get(slot));
    try out.set(p.a, schema.slot(.resistor, "r"), .{ .expr = text });
    p.report.add(.info, .oneway, st.line, "'{s}': {s}'s switch goes smoothly from one level to " ++
        "the other, and {s} has none that does: it is written as a resistor of the same " ++
        "values, which reads back as one", .{ st.get("name").atom, p.sourceOf(card), p.g.name });
    return out;
}

/// The name of the switch, with a `_` where its block has a device of the
/// name a target that goes by the first letter would give it: `rs1` of `s1`.
fn nameOf(a: Allocator, sc: *const Scope, st: *const Stmt) Allocator.Error![]const u8 {
    var name = st.get("name").atom;
    // Bound: each round passes one of the block's names.
    for (0..sc.stmts.len + 1) |_| {
        for (sc.stmts) |*s| {
            if (schema.info(s.kind).class != .device or s.get("name") != .atom) continue;
            const other = s.get("name").atom;
            if (other.len > 0 and std.ascii.toLower(other[0]) == 'r' and
                std.ascii.eqlIgnoreCase(other[1..], name)) break;
        } else return name;
        name = try a.print("{s}_", .{name});
    }
    unreachable;
}

/// The nearest card of the switch family named `name`, and whether it
/// stands in the switch's own block.
fn cardOf(sc: *const Scope, name: []const u8) ?struct { *const Stmt, bool } {
    var at: ?*const Scope = sc;
    while (at) |s| : (at = s.outer) for (s.stmts) |*st| {
        if (st.kind != .model or st.get("name") != .atom or st.get("family") != .atom) continue;
        if (std.ascii.eqlIgnoreCase(st.get("name").atom, name)) return .{ st, s == sc };
    };
    return null;
}

/// The value of the resistor, in canonical text. `own`: the names in the
/// card mean in the switch's block what they mean in the card's.
fn formula(
    p: *Pass,
    line: *const grammar.Smooth,
    card: *const Stmt,
    st: *const Stmt,
    own: bool,
) Allocator.Error!?[]const u8 {
    const a = p.a;
    const sg = dialects.find(p.sourceOf(card)).?;
    const th = for (sg.thresholds) |*t| {
        if (std.mem.eql(u8, t.family, line.family)) break t;
    } else unreachable; // `grammar.compile`: a `smooth` line has one
    const given: []const ir.Param = if (card.get("params") == .params)
        card.get("params").params
    else
        &.{};
    // Read as SPICE's middle and half width, they are levels again.
    const levels = (try expr.thresholds(a, sg, line.family, given, true)).params;
    const values = [_]ir.Value{
        try valueOf(a, levels, th.on, line.on),
        try valueOf(a, levels, th.off, line.off),
        try valueOf(a, levels, "ron", line.ron),
        try valueOf(a, levels, "roff", line.roff),
    };
    for (values) |v| if (v != .num and !own) return null;
    const on, const off, const ron, const roff = values;
    const span = try expr.arith(a, .sub, on, off);
    // Equal levels: it jumps, and SPICE's switch without hysteresis does.
    if (span == .num and span.num.toFloat() == 0) return null;
    const control = if (st.kind == .cswitch)
        try a.print("i({s})", .{textOf(st.get("vsrc"))})
    else
        try a.print("v({s},{s})", .{ textOf(st.get("cpos")), textOf(st.get("cneg")) });
    const t = try a.print("min(max(({s}-{s})/{s},0),1)", .{
        control, try factor(a, off), try factor(a, span),
    });
    return try a.print("{s}*exp(ln({s}/{s})*{s}*{s}*(3-2*{s}))", .{
        try factor(a, roff), try factor(a, ron), try factor(a, roff), t, t, t,
    });
}

fn valueOf(
    a: Allocator,
    params: []const ir.Param,
    key: []const u8,
    default: []const u8,
) Allocator.Error!ir.Value {
    var found: ?ir.Value = null;
    for (params) |x| if (std.ascii.eqlIgnoreCase(x.key, key)) {
        found = x.val;
    };
    // `grammar.compile` refuses a default that is no number.
    return found orelse .{ .num = try .of(a, std.fmt.parseFloat(f64, default) catch unreachable) };
}

/// A value as a factor of a product.
fn factor(a: Allocator, v: ir.Value) Allocator.Error![]const u8 {
    if (v == .num and v.num.toFloat() == 0) return "0"; // 0.5 - 0.5 is `0e-1`
    const text = try expr.canonText(a, v);
    return if (v == .num and text[0] != '-') text else a.print("({s})", .{text});
}

fn textOf(v: ir.Value) []const u8 {
    return switch (v) {
        .atom, .str, .expr => |s| s,
        else => "0",
    };
}

/// `stmts` without the cards every switch of which is a resistor now; a
/// card of a smooth switch that stays is said. `given`: the same
/// statements before the switches were written, whose cards `p` counted.
// Recursion: bounded by the nesting of blocks, ir.max_depth
fn cards(p: *Pass, stmts: []Stmt, given: []const Stmt) Allocator.Error![]Stmt {
    assert(stmts.len == given.len);
    var n: usize = 0;
    for (stmts, given) |*st, *was| {
        var cur = st.*;
        if (st.body.len > 0) cur.body = try cards(p, st.body, was.body);
        if (st.kind == .model and st.get("family") == .atom) {
            if (p.said.contains(was) and !p.kept.contains(was)) continue;
            if (p.lineOf(st, st.get("family").atom) != null) sayJump(p, st);
        }
        stmts[n] = cur;
        n += 1;
    }
    return stmts[0..n];
}

/// A smooth switch written as one that jumps, said on its card.
fn sayJump(p: *Pass, card: *const Stmt) void {
    assert(card.kind == .model);
    const name = if (card.get("name") == .atom) card.get("name").atom else "";
    p.report.add(.warning, .caveat, card.line, "model '{s}': {s}'s switch goes smoothly from " ++
        "one level to the other and {s}'s jumps, on at the one and off at the other: between " ++
        "them its circuit gets other values", .{ name, p.sourceOf(card), p.g.name });
}
