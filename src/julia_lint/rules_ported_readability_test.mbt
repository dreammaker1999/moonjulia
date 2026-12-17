///|
fn ported_public_settings(ids : Array[String]) -> @julia_lint.LintSettings {
  { select: ids, extend_select: [], ignore: [], }
}

///|
fn ported_public_findings(
  source : String,
  id : String,
) -> Array[@julia_lint.Finding] raise {
  let output = @julia_lint.lint_source(
    source,
    settings=ported_public_settings([id]),
  )
  assert_false(output.parse_failed)
  output.findings.filter(fn(finding) { finding.rule == id })
}

///|
fn ported_public_positive(source : String, id : String) -> Unit raise {
  let findings = ported_public_findings(source, id)
  if findings.length() != 1 {
    fail("expected one public " + id + " for:\n" + source)
  }
}

///|
fn ported_public_negative(source : String, id : String) -> Unit raise {
  let findings = ported_public_findings(source, id)
  if !findings.is_empty() {
    fail("unexpected public " + id + " for:\n" + source)
  }
}

///|
test "ported nine rules fire through public lint_source selection" {
  let cases = [
    ("comparison-negation", "!(a == b)\n", "!(a < b)\n"),
    ("eager-broadcast", "total = sum(abs.(xs))\n", "total = sum(abs, xs)\n"),
    (
      "index-from-length", "for i in 1:length(x)\n  println(x[i])\nend\n", "for i in 1:length(x)\n  println(i)\nend\n",
    ),
    ("length-findall", "n = length(findall(isodd, xs))\n", "n = length(xs)\n"),
    (
      "length-zero", "if length(xs) == 0\n  return\nend\n", "if length(xs) == 1\n  return\nend\n",
    ),
    (
      "redundant-boolean", "ready = ok ? true : false\n", "ready = ok ? true : true\n",
    ),
    (
      "sorted-extremum", "lowest = sort(scores)[1]\n", "second = sort(scores)[2]\n",
    ),
    (
      "typeof-comparison", "if typeof(x) == Integer\n  return\nend\n", "if typeof(x) === Integer\n  return\nend\n",
    ),
    ("discouraged-function", "exit(1)\n", "Base.exit(1)\n"),
  ]
  for (id, positive, negative) in cases {
    ported_public_positive(positive, id)
    ported_public_negative(negative, id)
  }
}
