# Usage: julia --project=. moonbit/tools/oracle_parse.jl all|statement|atom file.jl
using JuliaSyntax

rule = ARGS[1]
path = ARGS[2]
text = read(path, String)
try
    tree = if rule == "all"
        JuliaSyntax.parseall(JuliaSyntax.SyntaxNode, text, ignore_errors=true, ignore_warnings=true)
    elseif rule == "statement"
        JuliaSyntax.parsestmt(JuliaSyntax.SyntaxNode, text, ignore_errors=true, ignore_warnings=true)
    else
        JuliaSyntax.parseatom(JuliaSyntax.SyntaxNode, text, ignore_errors=true, ignore_warnings=true)
    end
    println(sprint(show, MIME"text/x.sexpression"(), tree))
catch err
    if err isa JuliaSyntax.ParseError
        println("PARSE_ERROR")
        for d in err.source.diagnostics
            println("DIAG ", d.first_byte, ":", d.last_byte, " ", d.level, " ", d.message)
        end
    else
        rethrow()
    end
end
