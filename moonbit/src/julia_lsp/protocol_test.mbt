///|
test "LSP Content-Length framing" {
  let message = @json.parse(
    "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\"}",
  ) catch {
    _ => fail("invalid JSON")
  }
  let framed = @julia_lsp.encode_message(message)
  let header_end = @julia_lsp.split_header(framed)
  assert_true(header_end is Some(_))
  match header_end {
    Some((body_start, length)) => {
      assert_true(body_start > 0)
      assert_true(length > 0)
      assert_eq(body_start + length, framed.length())
    }
    None => fail("header not found")
  }
}
