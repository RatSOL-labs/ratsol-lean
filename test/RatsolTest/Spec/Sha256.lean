import Ratsol.Spec.Sha256

/-!
# SHA-256: test vectors

The vectors of FIPS 180-4's examples (empty message, `abc`, the two-block 448-bit and 896-bit
messages), a message of 1000 bytes, and the lengths where padding needs one more block (55 bytes fit
in one block, 64 bytes do not). The expected values are those `shasum -a 256` prints.
-/

open Ratsol.Spec.Sha256

#guard hashHex "".toUTF8 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hashHex "abc".toUTF8 = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hashHex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
  = "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hashHex ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8
  = "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
#guard hashHex (String.ofList (List.replicate 1000 'a')).toUTF8
  = "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
#guard hashHex (String.ofList (List.replicate 55 'x')).toUTF8
  = "d5e285683cd4efc02d021a5c62014694958901005d6f71e89e0989fac77e4072"
#guard hashHex (String.ofList (List.replicate 64 'x')).toUTF8
  = "7ce100971f64e7001e8fe5a51973ecdfe1ced42befe7ee8d5fd6219506b5393c"
