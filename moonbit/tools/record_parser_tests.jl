# Record the real production/input/expected triples executed by test/parser.jl.
using JuliaSyntax
using Test

const OUT = ARGS[1]
const RECORDS = NamedTuple[]

# Load only the helper definitions, preventing the testsets from running.
test_text = read(joinpath(@__DIR__(), "..", "..", "test", "parser.jl"), String)
helper_end = findfirst("PARSE_ERROR = ", test_text)
helper_text = test_text[1:prevind(test_text, first(helper_end))]
tests_start = findfirst("tests = [", test_text)
tests_end = findfirst("\n]\n\n@testset \"Inline test cases\"", test_text)
tests_data = test_text[first(tests_start):first(tests_end)+1]
stmt_start = findfirst("parsestmt_test_specs = [", test_text)
stmt_end = findfirst("\n]\n\n@testset \"Parsestmt tests\"", test_text)
stmt_data = test_text[first(stmt_start):first(stmt_end)+1]
include_string(Main, helper_text, "parser_helpers.jl")
include_string(Main, "PARSE_ERROR = r\"\\(error\"\nwith_version(v, pair) = ((;v=v), pair[1]) => pair[2]", "parser_regex.jl")
include_string(Main, tests_data, "parser_tests_data.jl")
include_string(Main, stmt_data, "parser_stmt_data.jl")

# Replace the helper after its original definition; Julia allows this for a
# function defined in Main at top level.
function test_parse(production, input, expected; show_kws...)
    opts = NamedTuple()
    actual_input = input
    if !(input isa AbstractString)
        opts, actual_input = input
    end
    push!(RECORDS, (
        production=string(nameof(production)),
        input=actual_input,
        expected=expected isa AbstractString ? expected : nothing,
        regex=expected isa Regex,
        version=haskey(opts, :v) ? (opts.v.major, opts.v.minor) : nothing,
        keep_parens=get(show_kws, :keep_parens, true),
    ))
    return nothing
end

# Execute only the data/driver region with @test turned into a no-op would be
# complex. Instead evaluate the `tests` and parsestmt data now defined and
# iterate them directly, matching the driver loops.
for (production, specs) in tests
    for (input, output) in specs
        test_parse(production, input, output)
    end
end
for (input, output) in parsestmt_test_specs
    test_parse(JuliaSyntax.parse_stmts, input, output)
end

function js(s)
    s === nothing && return "null"
    io = IOBuffer()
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
            # Invalid UTF-8 cases are covered by byte-level tokenizer tests.
            # Return a sentinel consumed by the writer to skip this record.
            return nothing
        else; print(io, c)
        end
    end
    print(io, '"')
    String(take!(io))
end

open(OUT, "w") do io
    for r in RECORDS
        input_json = js(r.input)
        input_json === nothing && continue
        print(io, "{\"production\":", js(r.production),
              ",\"input\":", input_json,
              ",\"expected\":", js(r.expected),
              ",\"regex\":", r.regex ? "true" : "false")
        if r.version === nothing
            print(io, ",\"version\":null}\n")
        else
            print(io, ",\"version\":[", r.version[1], ",", r.version[2], "]}\n")
        end
    end
end
println("recorded ", length(RECORDS), " cases")
