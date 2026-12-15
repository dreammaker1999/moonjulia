# Record tokenizer cases from test/tokenize.jl.
#
# Static string literals occurring in the test file are extracted and
# tokenized.  The dynamically generated operator matrix ("dotted and
# suffixed operators") is evaluated separately because its inputs are built
# with string interpolation.
using JuliaSyntax
using JuliaSyntax: Kind, kind
using JuliaSyntax.Tokenize

const OUT = ARGS[1]
const TEST_FILE = joinpath(@__DIR__(), "..", "..", "test", "tokenize.jl")

# ---------------------------------------------------------------------------
# Extract all string literals from the test source using Julia's own parser.
# ---------------------------------------------------------------------------
function collect_strings!(ex, out::Vector{String})
    if ex isa AbstractString
        push!(out, ex)
    elseif ex isa Expr
        # Ignore the program text passed to `include` etc.; all literals here
        # are test inputs or expected token spellings.  Expected spellings are
        # harmless extra cases (they tokenize as ordinary identifiers).
        for a in ex.args
            collect_strings!(a, out)
        end
    end
end

source_text = read(TEST_FILE, String)
test_ast = Meta.parseall(source_text)
static_inputs = String[]
collect_strings!(test_ast, static_inputs)

# ---------------------------------------------------------------------------
# Dynamically generated operator cases, mirroring the testset.
# ---------------------------------------------------------------------------
@eval begin
    const _LEXER_MULTICHAR_OPERATORS = [
        "==", "===", "!=", "!==", "<=", ">=",
        "<<", ">>", ">>>", "//", "|>", "<|", "=>", "<--", "<-->",
    ]
    const _NON_SYMBOLIC_OPERATORS = Set([
        "ErrorInvalidOperator", "Error**", "Operator",
        ".", "..", "where", "isa", "in", ".'", "op=",
    ])
    function _all_symbolic_operators()
        ops = String[]
        for chars in values(JuliaSyntax.generic_operators_by_level), c in chars
            push!(ops, JuliaSyntax.normalize_identifier(string(c)))
        end
        op_range = reinterpret(UInt16, K"BEGIN_OPS"):reinterpret(UInt16, K"END_OPS")
        for k in reinterpret.(Kind, op_range)
            push!(ops, string(k))
        end
        append!(ops, _LEXER_MULTICHAR_OPERATORS)
        return unique!(filter(s -> !(s in _NON_SYMBOLIC_OPERATORS), ops))
    end
end

dynamic_inputs = String[]
for op in _all_symbolic_operators()
    for str in ("$(op)b", ".$(op)b", "a $op b", "a .$op b",
                "a $(op)₁ b", "a $(op)\u0304 b", "a .$(op)₁ b")
        push!(dynamic_inputs, str)
    end
end

# Deduplicate while preserving order.
inputs = unique!(vcat(static_inputs, dynamic_inputs))

function json_string(io::IO, s::AbstractString)
    print(io, '"')
    for c in s
        if c == '"'; print(io, "\\\"")
        elseif c == '\\'; print(io, "\\\\")
        elseif c == '\n'; print(io, "\\n")
        elseif c == '\r'; print(io, "\\r")
        elseif c == '\t'; print(io, "\\t")
        elseif c < '\x20'
            print(io, "\\u", lpad(string(UInt32(c), base=16), 4, '0'))
        elseif !isvalid(c)
            return false
        else
            print(io, c)
        end
    end
    print(io, '"')
    return true
end

nrecorded = 0
open(OUT, "w") do io
    for s in inputs
        bytes = codeunits(s)
        # Skip inputs that cannot be represented as valid UTF-8 JSON strings;
        # invalid UTF-8 byte sequences are covered by dedicated byte cases.
        valid = true
        for c in s
            if !isvalid(c)
                valid = false
                break
            end
        end
        valid || continue
        toks = collect(Tokenize.tokenize(IOBuffer(bytes)))
        print(io, "{\"input\":")
        json_string(io, s)
        print(io, ",\"tokens\":[")
        for (i, t) in enumerate(toks)
            i > 1 && print(io, ',')
            k = kind(t)
            print(io, "{\"start\":", t.startbyte,
                  ",\"end\":", t.endbyte + 1,
                  ",\"kind\":")
            json_string(io, string(k))
            print(io, ",\"prec\":", Int(t.op_precedence), '}')
        end
        println(io, "]}")
        global nrecorded += 1
    end
end
println("recorded ", nrecorded, " tokenizer cases from ", length(inputs), " inputs")
