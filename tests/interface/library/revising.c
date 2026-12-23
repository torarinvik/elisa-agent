/* Gives the streams of a loop's routes other parameters through elisa_agent.h alone:
 *     revising FITTED EXPERTS SAVED
 * FITTED holds an expert that answers with the parameter it is given, and 1 without one. EXPERTS holds one that sums and
 * revises itself. SAVED is a loop that the first format kept: the counts of its numbers and bytes, and then they. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { SMALL = 7, SHAPE = 20, REFUSED = 37, ROOM = 4, MOST = 1000 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

typedef struct {
    uint64_t numbers[MOST], count, bytes;
    uint8_t held[MOST];
} Loop;

static Loop opened(const char *folder) {
    ElisaAgentInput input = {"shown", "example.value", 0};
    ElisaAgentOutput output = {"sums", "example.sum", ROOM};
    uint64_t size[4];
    Loop loop = {.count = 0};
    REQUIRE(elisa_agent_loop_open(folder, &input, 1, &output, 1, 4, 0.5, "", 1, loop.numbers, MOST, loop.held, MOST, size, 4) == 0);
    REQUIRE(size[0] < MOST && size[1] <= MOST && size[2] == 1);
    loop.count = size[0];
    loop.bytes = size[1];
    return loop;
}

static int stepped(Loop *loop, uint8_t value) {
    int64_t size = 1, length;
    uint8_t answer[ROOM];
    REQUIRE(elisa_agent_loop_step(loop->numbers, loop->count, loop->held, loop->bytes, &size, 1, &value, 1, &length, 1, answer, ROOM) == 0);
    return length == 1 ? answer[0] : -1;
}

/* A turn that must not be asked for. */
static int32_t never(void *context, uint64_t steps, const int64_t *lengths, const uint8_t *answers, int64_t *sizes, uint8_t *entries) {
    (void)context, (void)steps, (void)lengths, (void)answers, (void)sizes, (void)entries;
    REQUIRE(!"a turn of a loop whose arrays are too short");
    return 1;
}

int main(int count, char **arguments) {
    REQUIRE(count == 4);
    Loop loop = opened(arguments[1]);
    uint64_t revision = 0, size = 0;
    const double seven = 7, wrong = -1;
#define INSTALL(expected, fresh, proposal, length) \
    elisa_agent_loop_install(loop.numbers, loop.count, loop.held, loop.bytes, 0, expected, fresh, 1, proposal, length, &revision, 1, &size, 1)
    REQUIRE(elisa_agent_loop_fitted_revision(loop.numbers, loop.count, loop.held, loop.bytes, 0, &revision, 1) == 0 && revision == 1);
    REQUIRE(elisa_agent_loop_fitted_revision(loop.numbers, loop.count, loop.held, loop.bytes, 1, &revision, 1) == SHAPE);
    REQUIRE(stepped(&loop, 5) == 1);
    /* The parameters take a number more than the loop has, and nothing changes until it has it. */
    REQUIRE(INSTALL(1, 1, &seven, 1) == SMALL && size == loop.count + 1 && stepped(&loop, 5) == 1);
    loop.count = size;
    REQUIRE(INSTALL(1, 0, &seven, 1) == REFUSED && INSTALL(1, 1, &wrong, 1) == REFUSED && INSTALL(2, 1, &seven, 1) == REFUSED);
    REQUIRE(INSTALL(1, 1, &seven, 1) == 0 && revision == 2 && stepped(&loop, 5) == 7);
    REQUIRE(INSTALL(2, 1, NULL, 0) == 0 && revision == 3 && stepped(&loop, 5) == 1);
    REQUIRE(INSTALL(3, 1, NULL, 0) == REFUSED);

    /* The other expert takes no parameters from the host and revises itself. */
    loop = opened(arguments[2]);
    REQUIRE(elisa_agent_loop_fitted_revision(loop.numbers, loop.count, loop.held, loop.bytes, 0, &revision, 1) == REFUSED);
    REQUIRE(elisa_agent_loop_review(loop.numbers, loop.count, loop.held, loop.bytes, 0, 1, 1, 0, &revision, 1) == REFUSED);
    REQUIRE(elisa_agent_loop_review(loop.numbers, loop.count, loop.held, loop.bytes, 0, 1, 1, 1, &revision, 1) == 0 && revision == 2);

    /* A loop of the first format is read. Its arrays are too short to be written in the present one. */
    FILE *file = fopen(arguments[3], "rb");
    uint64_t sizes[2], needed[2];
    REQUIRE(file && fread(sizes, sizeof *sizes, 2, file) == 2 && sizes[0] < MOST && sizes[1] <= MOST);
    REQUIRE(fread(loop.numbers, sizeof *loop.numbers, sizes[0], file) == sizes[0] && fread(loop.held, 1, sizes[1], file) == sizes[1]);
    fclose(file);
    REQUIRE(loop.numbers[0] == 1);
    REQUIRE(elisa_agent_loop_measure(loop.numbers, sizes[0], loop.held, sizes[1], needed, 2) == 0);
    REQUIRE(needed[0] == sizes[0] + 4 && needed[1] == sizes[1]);
    int64_t lengths, given[2] = {1, -1};
    uint64_t taken[1];
    uint8_t answer[ROOM], entry = 1;
    REQUIRE(elisa_agent_loop_step(loop.numbers, sizes[0], loop.held, sizes[1], given, 2, &entry, 1, &lengths, 1, answer, ROOM) == SMALL);
    REQUIRE(elisa_agent_loop_run(loop.numbers, sizes[0], loop.held, sizes[1], 3, (void *)never, NULL, NULL, taken, 1, given, 2, &entry, 1, &lengths, 1, answer, ROOM) == SMALL && taken[0] == 0);
    REQUIRE(elisa_agent_loop_reset(loop.numbers, sizes[0], loop.held, sizes[1]) == SMALL && loop.numbers[0] == 1);
    REQUIRE(elisa_agent_loop_reset(loop.numbers, needed[0], loop.held, needed[1]) == 0 && loop.numbers[0] == 2);
    loop.numbers[0] = 3;
    REQUIRE(elisa_agent_loop_measure(loop.numbers, needed[0], loop.held, needed[1], needed, 2) == SHAPE);
    return 0;
}
