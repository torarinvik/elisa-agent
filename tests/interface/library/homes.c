/* Named agents through elisa_agent_homes.h alone: homes FOLDER HOME, where FOLDER comes from package.sh and lists one
 * package, and HOME is not there yet. */
#include "elisa_agent.h"
#include "elisa_agent_homes.h"
#include "require.h"
#include <string.h>
#include <sys/stat.h>

enum { SHAPE = 20, SMALL = 87, NAME = 293, TAKEN, NO_AGENT, NO_INSTANCE, RUNNING, NO_PROGRAM, FILES, CHANGED, LOCK, PACKAGES, UNMATCHED };

#define TEXT(text) (const uint8_t *)(text), strlen(text)
/* A row whose texts each have a nought. The compiler adds the last one. */
#define ROW(texts) (const uint8_t *)(texts), sizeof(texts)

static char home[4096], folders[4096];
static size_t folders_size;

static int32_t run(int64_t instance, const uint8_t *arguments, size_t size, int64_t *ended) {
    return elisa_agent_homes_run(TEXT(home), TEXT("worker"), instance, arguments, size, ended, 1);
}

int main(int count, char **arguments) {
    uint8_t text[8192], other[8192], digits[65] = {0};
    uint64_t size = 1, again = 0;
    int64_t ended = 0;
    char path[8192];
    struct stat found;
    REQUIRE(count == 3 && strlen(arguments[1]) < 4000 && strlen(arguments[2]) < 4000);
    folders_size = (size_t)snprintf(folders, sizeof folders, "%s", arguments[1]) + 1;
    snprintf(home, sizeof home, "%s", arguments[2]);
    const uint8_t *offered = (const uint8_t *)folders;

    ANSWERS(0, elisa_agent_homes_names(TEXT(home), text, sizeof text, &size, 1));
    REQUIRE(size == 0);
    ANSWERS(NAME, elisa_agent_homes_create(TEXT(home), offered, folders_size, TEXT("Worker")));
    ANSWERS(SHAPE, elisa_agent_homes_create(TEXT(home), offered, folders_size - 1, TEXT("worker")));
    ANSWERS(PACKAGES, elisa_agent_homes_create(TEXT(home), ROW("/no/such/folder"), TEXT("worker")));
    ANSWERS(NO_AGENT, elisa_agent_homes_lock(TEXT(home), TEXT("worker"), text, sizeof text, &size, 1));
    ANSWERS(0, elisa_agent_homes_create(TEXT(home), offered, folders_size, TEXT("worker")));
    ANSWERS(TAKEN, elisa_agent_homes_create(TEXT(home), offered, folders_size, TEXT("worker")));

    /* The lock makes the same agent under another name, but not without its package. */
    ANSWERS(SMALL, elisa_agent_homes_lock(TEXT(home), TEXT("worker"), text, 3, &size, 1));
    REQUIRE(size > 3 && size < sizeof text);
    ANSWERS(0, elisa_agent_homes_lock(TEXT(home), TEXT("worker"), text, sizeof text, &size, 1));
    snprintf(path, sizeof path, "%s/agents/worker/agent.lock", home);
    ANSWERS(UNMATCHED, elisa_agent_homes_install(TEXT(home), NULL, 0, TEXT(path), TEXT("copy"), other, sizeof other, &again, 1));
    REQUIRE(again > 0 && memcmp(other, "package example ", 16) == 0 && other[again - 1] == '\n');
    ANSWERS(FILES, elisa_agent_homes_install(TEXT(home), offered, folders_size, TEXT("/no/such/lock"), TEXT("copy"), other, sizeof other, &again, 1));
    ANSWERS(0, elisa_agent_homes_install(TEXT(home), offered, folders_size, TEXT(path), TEXT("copy"), other, sizeof other, &again, 1));
    REQUIRE(again == 0);
    ANSWERS(0, elisa_agent_homes_lock(TEXT(home), TEXT("copy"), other, sizeof other, &again, 1));
    REQUIRE(again == size && memcmp(text, other, size) == 0);
    ANSWERS(0, elisa_agent_homes_names(TEXT(home), text, sizeof text, &size, 1));
    REQUIRE(size == 12 && memcmp(text, "copy\0worker", 12) == 0);

    ANSWERS(0, run(0, ROW("sh\0-c\0test \"$ELISA_AGENT_NAME\" = worker && touch \"$ELISA_AGENT_STATE/kept\" && exit 7"), &ended));
    REQUIRE(ended == 7);
    ANSWERS(0, run(1, ROW("sh\0-c\0test -f \"$ELISA_AGENT_STATE/kept\" && kill -9 $$"), &ended));
    REQUIRE(ended == -9);
    ANSWERS(NO_INSTANCE, run(2, ROW("true"), &ended));
    ANSWERS(NO_PROGRAM, run(1, ROW("/no/such/program"), &ended));
    ANSWERS(NO_PROGRAM, run(1, NULL, 0, &ended));

    snprintf(path, sizeof path, "%s/agents/worker/agent.lock", home);
    ANSWERS(0, elisa_agent_homes_admit(TEXT(home), TEXT(path), digits, 64));
    int64_t held = 0;
    for (int turn = 0; turn < 3000; turn++) {
        ANSWERS(0, elisa_agent_homes_admit(TEXT(home), TEXT(path), digits, 64));
        ANSWERS(0, elisa_agent_homes_names(TEXT(home), text, sizeof text, &size, 1));
        if (turn == 1000) held = most_held();
    }
    REQUIRE(most_held() - held < 1 << 20);
    snprintf(path, sizeof path, "%s/blobs/sha256/%s", home, (char *)digits);
    REQUIRE(stat(path, &found) == 0 && (found.st_mode & 0777) == 0400);
    ANSWERS(FILES, elisa_agent_homes_admit(TEXT(home), TEXT("/no/such/file"), digits, 64));
    return 0;
}
