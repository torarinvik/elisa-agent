#!/bin/sh
# Writes a package folder by hand: package.sh FOLDER LIBRARY, where LIBRARY is built from tests/interface/described.elisa.
set -eu
folder=$1
mkdir -p "$folder/store" "$folder/blobs/sha256"

digest() {
    shasum -a 256 "$1" | cut -d ' ' -f 1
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
cat > "$folder/agent.lock" <<LOCK
{
  "elisa-agent-lock": 1,
  "core": {"name": "nca", "version": "0"},
  "packages": [{"name": "example", "distribution": null, "version": "1", "ref": "$package"}]
}
LOCK
