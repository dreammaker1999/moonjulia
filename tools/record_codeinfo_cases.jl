# Record field-normalized Core.CodeInfo/CFG/def-use from JuliaLowering.
#
# Usage:
#   julia --project=. moonbit/tools/record_codeinfo_cases.jl <cases.tsv> <out.b64> [limit]
#
# The input TSV is the same format as record_lowering_cases.jl. Each output
# line is base64 or "-" and aligns with an input record. Cases that do not
# produce a CodeInfo are emitted as empty payloads.
using Base64

const JL_ROOT = normpath(joinpath(@__DIR__, "..", "..", "..", "JuliaLowering"))
include(joinpath(JL_ROOT, "src", "JuliaLowering.jl"))
using .JuliaLowering
using JuliaSyntax
using Base: SyntaxContext, @mknode
using .JuliaLowering: @ast

# Test-only macro copied from JuliaLowering/test/utils.jl. It is deliberately
# not looked up on JuliaLowering itself: the official test installs it in each
# fresh TestMod before evaluating the preamble and cases.
macro ast_(tree)
    quote
        srcref = $(@mknode(; head=:tombstone, source=__source__,
            context=SyntaxContext(JuliaLowering, JuliaLowering.JL_NEW_EDITION)))
        @ast _ srcref $tree
    end
end

is_broken(flags) = "b" in split(flags, ',')
expects_error(flags) = "e" in split(flags, ',')

function read_cases(path)
    result = NamedTuple[]
    for line in eachline(path)
        isempty(strip(line)) && continue
        f = split(line, '\t')
        length(f) < 8 && continue
        dec(s) = base64decode(s) |> String
        push!(result, (; file=f[1], index=parse(Int, f[2]), flags=f[3],
            description=dec(f[5]), preamble=dec(f[6]), input=dec(f[7])))
    end
    result
end

function parse_case(input)
    JuliaSyntax.parsestmt(JuliaLowering.SyntaxTree, input;
        version=VersionNumber(JuliaLowering.JL_NEW_EDITION))
end

function last_expr(st)
    JuliaSyntax.head(st) === :toplevel || return st
    kids = JuliaSyntax.children(st)
    meaningful = filter(c -> JuliaSyntax.head(c) !== :nothing, kids)
    isempty(meaningful) && return st
    result = meaningful[end]
    JuliaSyntax.head(result) === :toplevel ? st : result
end

function setup_case_module(preamble)
    mod = Module(:TestMod)
    Base.set_syntax_version(mod, JuliaLowering.JL_NEW_EDITION)
    Base.eval(mod, :(const JuliaLowering = $JuliaLowering))
    Base.eval(mod, :(const var"@ast_" = $(getfield(@__MODULE__, Symbol("@ast_")))))
    JuliaLowering.include_string(mod, preamble)
    mod
end

function lower_case(mod, st)
    # Total hack from the official test utils, until @ast_ is implemented as a
    # new-style macro.
    if (JuliaSyntax.head(st) === :macrocall &&
        JuliaSyntax.head(st[1]) === :identifier &&
        JuliaLowering.syntax_name(st[1]) == "@ast_")
        st = Base.eval(mod, JuliaLowering.est_to_expr(st))
    end
    JuliaLowering.lower(mod, st)
end

function is_expected_lowering_exception(e)
    e isa JuliaLowering.LoweringError ||
        e isa JuliaLowering.MacroExpansionError
end

function collect_codeinfos!(st, out, seen=Set{UInt}())
    oid = objectid(st)
    oid in seen && return
    push!(seen, oid)
    if JuliaSyntax.head(st) === :code_info && JuliaSyntax.numchildren(st) > 0
        first = JuliaSyntax.children(st)[1]
        if first.value isa Vector{JuliaLowering.Slot}
            push!(out, st)
        end
    end
    for c in JuliaSyntax.children(st)
        collect_codeinfos!(c, out, seen)
    end
end

q(s) = sprint(show, String(s))

function fmt_value(io, x)
    if x isa Core.SlotNumber
        print(io, "Slot(", x.id, ")")
    elseif x isa Core.SSAValue
        print(io, "SSA(", x.id, ")")
    elseif x isa Core.Argument
        print(io, "Argument(", x.n, ")")
    elseif x isa Core.PhiNode
        print(io, "PhiNode(edges=[", join(x.edges, ','), "],values=[")
        for (i, v) in enumerate(x.values)
            i > 1 && print(io, ',')
            if isassigned(x.values, i)
                fmt_value(io, v)
            else
                print(io, "#undef")
            end
        end
        print(io, "])")
    elseif x isa GlobalRef
        modname = replace(string(x.mod), "Main." => "")
        print(io, "Global(", modname, '.', x.name, ")")
    elseif x isa Core.QuoteNode
        print(io, "Quote(")
        fmt_value(io, x.value)
        print(io, ')')
    elseif x isa Symbol
        print(io, "Symbol(", q(x), ")")
    elseif x isa Core.ReturnNode
        print(io, "return(")
        isdefined(x, :val) ? fmt_value(io, x.val) : print(io, "undef")
        print(io, ')')
    elseif x isa Core.PiNode
        print(io, "PiNode(")
        fmt_value(io, x.val)
        if x.typ isa Core.Const
            print(io, ",Const(", x.typ.val, "))")
        else
            print(io, ",Type(", x.typ, "))")
        end
    elseif x isa Core.PhiCNode
        print(io, "PhiCNode(values=[")
        for (i, v) in enumerate(x.values)
            i > 1 && print(io, ',')
            if isassigned(x.values, i)
                fmt_value(io, v)
            else
                print(io, "#undef")
            end
        end
        print(io, "])")
    elseif x isa Core.UpsilonNode
        print(io, "UpsilonNode(")
        if isdefined(x, :val)
            fmt_value(io, x.val)
        end
        print(io, ')')
    elseif x isa Core.GotoNode
        print(io, "goto ", x.label)
    elseif x isa Core.GotoIfNot
        print(io, "gotoifnot ")
        fmt_value(io, x.cond)
        print(io, " dest=", x.dest)
    elseif x isa Core.EnterNode
        print(io, "enter dest=", x.catch_dest, " scope=")
        isdefined(x, :scope) ? fmt_value(io, x.scope) : print(io, "nothing")
    elseif x isa Core.NewvarNode
        print(io, "newvar ")
        fmt_value(io, x.slot)
    elseif x isa Expr
        print(io, "Expr(", q(x.head))
        for a in x.args
            print(io, ',')
            fmt_value(io, a)
        end
        print(io, ')')
    elseif x isa Nothing
        print(io, "Literal(Nothing)")
    elseif x isa Bool
        print(io, "Literal(Bool,", x, ")")
    elseif x isa Int64
        print(io, "Literal(Int64,", x, ")")
    elseif x isa Int32
        print(io, "Literal(Int32,", x, ")")
    elseif x isa Int16
        print(io, "Literal(Int16,", x, ")")
    elseif x isa Int8
        print(io, "Literal(Int8,", x, ")")
    elseif x isa UInt64
        print(io, "Literal(UInt64,", x, ")")
    elseif x isa UInt32
        print(io, "Literal(UInt32,", x, ")")
    elseif x isa UInt16
        print(io, "Literal(UInt16,", x, ")")
    elseif x isa UInt8
        print(io, "Literal(UInt8,", Int(x), ")")
    elseif x isa Float64
        print(io, "Literal(Float64,bits=", reinterpret(Int64, x), ")")
    elseif x isa Float32
        print(io, "Literal(Float32,bits=", reinterpret(Int32, x), ")")
    elseif x isa Char
        print(io, "Literal(Char,", UInt32(x), ")")
    elseif x isa AbstractString
        print(io, "Literal(String,", q(x), ")")
    elseif x isa Core.CodeInfo
        print(io, "CodeInfo(nested)")
    elseif x isa Module
        print(io, "Module(", replace(string(x), "Main." => ""), ")")
    else
        print(io, "Opaque(", typeof(x), ',', q(repr(x)), ")")
    end
end

function fmt_ci(io, ci, modname)
    println(io, "CODEINFO id=0 module=", replace(string(modname), "Main." => ""))
    # debuginfo is normalized until compressed source tables are implemented.
    println(io, "  debuginfo=NullDebugInfo")
    println(io, "  ssavaluetypes=", ci.ssavaluetypes)
    println(io, "  ssaflags=[", join(ci.ssaflags, ','), ']')
    println(io, "  slotnames=[", join(map(q, ci.slotnames), ','), ']')
    println(io, "  slotflags=[", join(ci.slotflags, ','), ']')
    println(io, "  slottypes=", ci.slottypes)
    println(io, "  rettype=", ci.rettype)
    println(io, "  parent=", ci.parent)
    println(io, "  edges=", ci.edges)
    println(io, "  min_world=", ci.min_world)
    println(io, "  max_world=", ci.max_world)
    println(io, "  method_for_inference_limit_heuristics=", ci.method_for_inference_limit_heuristics)
    println(io, "  nargs=", ci.nargs)
    println(io, "  propagate_inbounds=", ci.propagate_inbounds)
    println(io, "  has_fcall=", ci.has_fcall)
    println(io, "  has_image_globalref=", ci.has_image_globalref)
    println(io, "  nospecializeinfer=", ci.nospecializeinfer)
    println(io, "  isva=", ci.isva)
    println(io, "  inlining=", ci.inlining)
    println(io, "  constprop=", ci.constprop)
    println(io, "  purity=", ci.purity)
    println(io, "  inlining_cost=", ci.inlining_cost)
    println(io, "  statements=", length(ci.code))
    for (i, st) in enumerate(ci.code)
        print(io, "  ", i, ' ')
        fmt_value(io, st)
        println(io)
    end
end

function fmt_cfg(io, ci)
    cfg = Base.Compiler.compute_basic_blocks(ci.code)
    println(io, "CFG")
    println(io, "index=[", join(cfg.index, ','), ']')
    for (i, b) in enumerate(cfg.blocks)
        print(io, "block ", i, " range=", first(b.stmts), ':', last(b.stmts))
        println(io, " preds=[", join(b.preds, ','), "] succs=[", join(b.succs, ','), ']')
    end
    du = Base.Compiler.scan_slot_def_use(Int(ci.nargs), ci, ci.code)
    println(io, "DEFUSE")
    for (i, x) in enumerate(du)
        println(io, "slot ", i, " defs=[", join(x.defs, ','), "] uses=[", join(x.uses, ','), ']')
    end
    issues = try
        Base.Compiler.validate_code!(ci)
        String[]
    catch e
        [sprint(showerror, e)]
    end
    println(io, "VALIDATION skipped")
end

function main()
    cases_path, out_path = ARGS[1:2]
    limit = length(ARGS) >= 3 ? parse(Int, ARGS[3]) : typemax(Int)
    cases = read_cases(cases_path)
    results = String[]
    current_file = ""
    mod = Module(:TestMod)
    preamble_error = nothing
    emitted = 0
    for c in cases
        if c.file != current_file
            current_file = c.file
            preamble_error = nothing
            try
                mod = setup_case_module(c.preamble)
            catch e
                preamble_error = e
            end
        end
        if is_broken(c.flags)
            push!(results, "")
            continue
        end
        text = ""
        try
            preamble_error === nothing || throw(preamble_error)
            st = parse_case(c.input)
            ex = lower_case(mod, last_expr(st))
            nodes = Any[]
            collect_codeinfos!(ex, nodes)
            if !isempty(nodes)
                io = IOBuffer()
                for (j, node) in enumerate(nodes)
                    if j > 1
                        # Match format_lowered_codeinfo: a blank line before
                        # each nested segment and one flat BEGIN/END pair.
                        println(io)
                        println(io, "NESTED BEGIN")
                    end
                    JuliaLowering.add_debuginfo!(node)
                    ci = JuliaLowering.to_code_info(node)
                    fmt_ci(io, ci, mod)
                    fmt_cfg(io, ci)
                    if j > 1
                        println(io, "NESTED END")
                    end
                end
                text = String(take!(io))
                emitted += 1
            end
        catch e
            if preamble_error === nothing && expects_error(c.flags) &&
                    is_expected_lowering_exception(e)
                text = ""
            else
                text = "ORACLE_ERROR: " * sprint(showerror, e)
            end
        end
        push!(results, base64encode(text))
        emitted >= limit && break
    end
    while length(results) < length(cases)
        push!(results, "")
    end
    write(out_path, join(results, '\n') * '\n')
    println("recorded ", length(results), " cases; codeinfo-producing=", emitted, " -> ", out_path)
end

if abspath(PROGRAM_FILE) == @__FILE__
    main()
end
