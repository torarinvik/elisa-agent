#!/bin/sh
# Writes a package folder by hand: package.sh FOLDER LIBRARY, where LIBRARY is built from tests/interface/described.elisa.
set -eu
folder=$1
mkdir -p "$folder/store" "$folder/blobs/sha256"

# Linux has `sha256sum` where nothing else is installed, and macOS has `shasum`.
digest() {
    if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}

# Keeps an object's canonical encoding under its digest and prints its reference.
kept() {
    printf '%s' "$1" > "$folder/object"
    named=$(digest "$folder/object")
    mv "$folder/object" "$folder/store/$named.json"
    printf 'sha256:%s' "$named"
}

code=$(digest "$2")
cp "$2" "$folder/blobs/sha256/$code"
contract='{"inputs":["example.value"],"output":"example.byte","relevant":[],"slots":[]}'
manifest() {
    printf '{"calls":[],"contract":%s,"cost":2.0,"effects":[],"expected_calls":null,"module_id":"%s","version":"1.0"}' "$contract" "$1"
}
expert() {
    printf '{"arguments":{},"entry":"example/first@1","kind":"primitive","manifest":%s,"size":0,"weights":"sha256:%s"}' "$(manifest "$1")" "$code"
}
first=$(kept "$(expert example.first)")
# An object that says something else of the same library.
other=$(kept "$(expert example.other)")
package=$(kept "{\"effects\":[],\"exports\":null,\"kind\":\"composite\",\"members\":[\"$first\",\"$other\"],\"name\":\"example\",\"requires\":[],\"version\":\"1\"}")
kept "{\"claim\":{\"wrong\":0.25},\"claim_kind\":\"audit\",\"issuer\":\"scheme:0aff\",\"kind\":\"attestation\",\"signature\":\"0102\",\"subject\":\"$package\"}" > /dev/null
# A claim signed with the third key of RFC 8032, and one that says something else under the same signature.
key=fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025
signature=5d578eeb61b14faf186ee4a944323af133e76f757b5149a44c733fa5c4c1d682\
fb3b051708e1a7cef99b1402759d6513e51a4f041676da1bdd5979c983fe2b04
empty=$(kept '{"effects":[],"exports":null,"kind":"composite","members":[],"name":"empty","requires":[],"version":"1"}')
for value in 1 2; do
    kept "{\"claim\":{\"value\":$value},\"claim_kind\":\"claim\",\"issuer\":\"ed25519:$key\",\"kind\":\"attestation\",\"signature\":\"$signature\",\"subject\":\"$empty\"}" > /dev/null
done
# What issuers say of the first expert: how it did on a benchmark, that it never fails, and that an output was refuted.
says() {
    kept "{\"claim\":{$3},\"claim_kind\":\"$1\",\"issuer\":\"$2\",\"kind\":\"attestation\",\"signature\":\"\",\"subject\":\"$first\"}" > /dev/null
}
says evaluation examiner "\"benchmark\":\"example.benchmark\",\"identity\":\"$first\",\"outcomes\":\"1101\""
says evaluation agreeing "\"benchmark\":\"example.benchmark\",\"identity\":\"$first\",\"outcomes\":\"1101\""
says evaluation rival "\"benchmark\":\"example.benchmark\",\"identity\":\"$first\",\"outcomes\":\"1111\""
says exact prover "\"identity\":\"$first\",\"reason\":\"by construction\""
says purity examiner "\"checked\":9,\"identity\":\"$first\",\"mismatches\":1"
cat > "$folder/agent.lock" <<LOCK
{
  "elisa-agent-lock": 1,
  "core": {"name": "nca", "version": "0"},
  "packages": [{"name": "example", "distribution": null, "version": "1", "ref": "$package"}]
}
LOCK
