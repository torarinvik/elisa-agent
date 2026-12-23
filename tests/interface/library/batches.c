/* Runs routed batches that a store keeps: batches EXPERTS DESCRIBER STORE, where the folder EXPERTS holds
 * tests/interface/described.elisa built as a library, DESCRIBER is tests/native/describer.elisa built as one, and no file
 * begins with STORE. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "elisa_agent.h"
#include "elisa_agent_batches.h"
#include "require.h"

enum { STORAGE = 4, SHAPE = 20, CONFIGURATION = 30, ABSENT = 161, SMALL = 162, MALFORMED = 180, UNKNOWN = 181 };
enum { ROWS = 16, BATCHES = 60, COST = 2 };

typedef struct {
    uint8_t bytes[4096];
    size_t size;
} Record;

static void put(Record *record, const void *bytes, size_t size) {
    REQUIRE(record->size + size <= sizeof record->bytes);
    memcpy(record->bytes + record->size, bytes, size);
    record->size += size;
}

static void word(Record *record, uint32_t value) { put(record, &value, sizeof value); }
static void whole(Record *record, int64_t value) { put(record, &value, sizeof value); }
static void real(Record *record, double value) { put(record, &value, sizeof value); }

static void text(Record *record, const char *value) {
    word(record, (uint32_t)strlen(value));
    put(record, value, strlen(value));
}

/* One expert, asked for every value, with descriptions of one number. The test runs on little-endian machines. */
static Record configured(const char *experts, const char *describer, const char *identity, double sharpness) {
    Record record = {{0}, 0};
    const int64_t terms[5] = {COST * ROWS, -1, 1, -1, -1};
    put(&record, "NCAR", 4);
    word(&record, 1);
    text(&record, experts);
    text(&record, describer);
    whole(&record, 1);
    real(&record, sharpness);
    word(&record, 0);
    real(&record, 1);
    word(&record, 1);
    text(&record, identity);
    text(&record, "1.0");
    whole(&record, 0);
    whole(&record, -1);
    word(&record, 0);
    word(&record, 1);
    real(&record, 1);
    word(&record, 0);
    text(&record, "example.value");
    text(&record, "example.byte");
    word(&record, 5);
    put(&record, terms, sizeof terms);
    real(&record, 0);
    return record;
}

static void added(const char *store, int64_t batch) {
    uint8_t values[ROWS];
    int64_t ends[ROWS], number;
    double feedback[ROWS];
    for (int row = 0; row < ROWS; row++) {
        values[row] = (uint8_t)(batch * 7 + row);
        ends[row] = row + 1;
        feedback[row] = row % 3 ? 1 : 0;
    }
    ANSWERS(SHAPE, elisa_agent_batches_add(store, values, ROWS, ends, ROWS - 1, feedback, ROWS - 1, &number, 1));
    ANSWERS(0, elisa_agent_batches_add(store, values, ROWS, ends, ROWS, feedback, ROWS, &number, 1));
    REQUIRE(number == batch);
}

static void answered(const char *store, int64_t batch) {
    int64_t counts[5], choices[ROWS], lengths[ROWS];
    uint8_t answers[ROWS];
    ANSWERS(SMALL, elisa_agent_batches_result(store, batch, counts, 5, NULL, 0, NULL, 0, NULL, 0));
    REQUIRE(counts[0] == COST * ROWS && counts[1] == ROWS && counts[2] == ROWS && counts[3] == ROWS && counts[4] == ROWS);
    ANSWERS(0, elisa_agent_batches_result(store, batch, counts, 5, choices, ROWS, lengths, ROWS, answers, ROWS));
    for (int row = 0; row < ROWS; row++)
        REQUIRE(choices[row] == 0 && lengths[row] == 1 && answers[row] == (uint8_t)(batch * 7 + row));
}

int main(int argc, char **argv) {
    char refused[4096];
    int64_t done, counts[5];
    REQUIRE(argc == 4);
    const char *store = argv[3];
    REQUIRE((size_t)snprintf(refused, sizeof refused, "%s.refused", store) < sizeof refused);
    Record good = configured(argv[1], argv[2], "example.first", 1), bad = configured(argv[1], argv[2], "example.first", 0);
    Record unknown = configured(argv[1], argv[2], "example.other", 1);
    ANSWERS(MALFORMED, elisa_agent_batches_create(refused, 7, good.bytes, good.size - 1));
    ANSWERS(CONFIGURATION, elisa_agent_batches_create(refused, 7, bad.bytes, bad.size));
    ANSWERS(0, elisa_agent_batches_create(refused, 7, unknown.bytes, unknown.size));
    ANSWERS(UNKNOWN, elisa_agent_batches_run(refused, -1, &done, 1));

    ANSWERS(0, elisa_agent_batches_create(store, 7, good.bytes, good.size));
    REQUIRE(elisa_agent_batches_create(store, 7, good.bytes, good.size) != 0);
    ANSWERS(0, elisa_agent_batches_run(store, -1, &done, 1));
    REQUIRE(done == 0);
    for (int64_t batch = 0; batch < BATCHES; batch++)
        added(store, batch);
    /* The library's limit on open expert libraries holds for this part too. */
    int64_t open;
    ANSWERS(0, elisa_agent_keep_libraries(4, &open, 1));
    ANSWERS(0, elisa_agent_batches_run(store, 2, &done, 1));
    REQUIRE(done == 2);
    ANSWERS(0, elisa_agent_keep_libraries(4, &open, 1));
    REQUIRE(open > 0);
    ANSWERS(0, elisa_agent_keep_libraries(0, &open, 1));
    REQUIRE(open == 0);
    answered(store, 1);
    ANSWERS(ABSENT, elisa_agent_batches_result(store, 2, counts, 5, NULL, 0, NULL, 0, NULL, 0));

    /* A full disk refuses a batch and leaves those before it. */
    pid_t child = fork();
    REQUIRE(child >= 0);
    if (child == 0) {
        struct rlimit limit;
        signal(SIGXFSZ, SIG_IGN);
        REQUIRE(getrlimit(RLIMIT_FSIZE, &limit) == 0);
        limit.rlim_cur = 1024;
        REQUIRE(setrlimit(RLIMIT_FSIZE, &limit) == 0);
        ANSWERS(STORAGE, elisa_agent_batches_run(store, 1, &done, 1));
        _exit(0);
    }
    int ended;
    REQUIRE(waitpid(child, &ended, 0) == child && WIFEXITED(ended) && WEXITSTATUS(ended) == 0);
    ANSWERS(0, elisa_agent_batches_run(store, 0, &done, 1));
    REQUIRE(done == 2);

    /* Runs that are killed at any moment go on where they were. */
    for (int attempt = 0; attempt < 12 && done < BATCHES; attempt++) {
        child = fork();
        REQUIRE(child >= 0);
        if (child == 0) {
            int64_t reached;
            _exit(elisa_agent_batches_run(store, -1, &reached, 1));
        }
        nanosleep(&(struct timespec){0, 7000000L * (attempt + 1)}, NULL);
        kill(child, SIGKILL);
        REQUIRE(waitpid(child, &ended, 0) == child);
        int64_t before = done;
        ANSWERS(0, elisa_agent_batches_run(store, 0, &done, 1));
        REQUIRE(done >= before);
    }
    ANSWERS(0, elisa_agent_batches_run(store, -1, &done, 1));
    REQUIRE(done == BATCHES);
    for (int64_t batch = 0; batch < BATCHES; batch++)
        answered(store, batch);
    added(store, BATCHES);
    ANSWERS(0, elisa_agent_batches_run(store, -1, &done, 1));
    REQUIRE(done == BATCHES + 1);
    puts("batches: ok");
    return 0;
}
