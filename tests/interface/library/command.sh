#!/bin/sh
# Manages named agents with the program: command.sh PROGRAM FOLDER HOME, where FOLDER comes from package.sh.
set -eu
program=$1
export ELISA_AGENT_PACKAGES=$2 ELISA_AGENT_HOME=$3
rm -rf "$ELISA_AGENT_HOME"

# The rest of the line is the status and the command that shall end with it.
ends() {
    wanted=$1
    shift
    status=0
    "$@" > "$ELISA_AGENT_HOME.said" 2>&1 || status=$?
    if [ "$status" -ne "$wanted" ]; then
        echo "$* ended with $status instead of $wanted:" >&2
        cat "$ELISA_AGENT_HOME.said" >&2
        exit 1
    fi
}

says() {
    grep -qF -e "$1" "$ELISA_AGENT_HOME.said" || { echo "no '$1' in:" >&2; cat "$ELISA_AGENT_HOME.said" >&2; exit 1; }
}

ends 2 "$program"
ends 2 "$program" create
ends 2 "$program" resume worker first -- true
ends 2 "$program" add reader --with
ends 0 "$program" --help
says "resume NAME INSTANCE"
says "add NAME[@VERSION]"
ends 1 env ELISA_AGENT_INDEX=/no/such/index "$program" add reader
says "git clone failed: "
ends 1 env ELISA_AGENT_HOME= ELISAPKG_HOME= HOME= "$program" list
says "state the agent home in ELISA_AGENT_HOME"
ends 0 "$program" list
ends 0 "$program" packages
says "example  None 1  sha256:"
ends 1 "$program" create Worker
says "is not an agent name"
ends 0 "$program" create worker
says "created agent worker with 1 packages"
ends 1 "$program" create worker
says "already exists"
ends 0 "$program" export worker
cp "$ELISA_AGENT_HOME.said" "$ELISA_AGENT_HOME.lock"
ends 0 "$program" install "$ELISA_AGENT_HOME.lock" --name copy
ends 0 "$program" export copy
cmp "$ELISA_AGENT_HOME.said" "$ELISA_AGENT_HOME.lock"
ends 0 "$program" list
says "copy  1 packages"
says "worker  1 packages"
for name in "$ELISA_AGENT_PACKAGES"/store/*.json; do cmp "$name" "$ELISA_AGENT_HOME/store/$(basename "$name")"; done
for name in "$ELISA_AGENT_PACKAGES"/blobs/sha256/*; do cmp "$name" "$ELISA_AGENT_HOME/blobs/sha256/$(basename "$name")"; done
ends 7 "$program" spawn worker -- sh -c 'echo "$ELISA_AGENT_NAME" > "$ELISA_AGENT_STATE/name"; exit 7'
ends 0 "$program" resume worker 1 -- sh -c 'test "$(cat "$ELISA_AGENT_STATE/name")" = worker && test -f "$ELISA_AGENT_LOCK" && test -d "$ELISA_AGENT_STORE"'
ends 1 "$program" resume worker 2 -- true
says "has no such instance"
ends 1 "$program" resume worker 1 -- "$program" resume worker 1 -- true
says "already has a running host"
ends 1 "$program" spawn worker -- /no/such/program
says "cannot be started"
ends 1 "$program" spawn stranger -- true
says "does not exist"
ELISA_AGENT_PACKAGES= ends 1 "$program" spawn worker -- true
says "package example (None 1) is not installed"
ELISA_AGENT_PACKAGES=/no/such/folder ends 1 "$program" packages
says "what is offered is not a sound folder of packages"
rm -rf "$ELISA_AGENT_HOME" "$ELISA_AGENT_HOME.said" "$ELISA_AGENT_HOME.lock"
