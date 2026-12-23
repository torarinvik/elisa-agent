/* Continuing a line, joining names and cutting slots, through elisa_agent_searches.h alone. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SMALL = 87, MALFORMED = 200, STOPPED = 202, SHAPE = 20 };

struct values { int64_t held[400], count, allowed; };

static int64_t kept(struct values *values, int64_t value) {
    REQUIRE(values->count < 400);
    values->held[values->count] = value;
    return values->count++;
}

/* Way 0 adds a step, way 1 multiplies by one where the first value divides the second. */
static int64_t ask(uintptr_t context, int64_t question, int64_t way, int64_t first, int64_t second, int64_t place) {
    struct values *values = (struct values *)context;
    int64_t one = values->held[first], other = values->held[second];
    if (values->allowed-- == 0) return -2;
    if (question == 2) return one == other;
    REQUIRE(place > 0 && way < 2);
    if (question == 1) return kept(values, way ? one * other : one + other);
    if (way) return one && other % one == 0 ? kept(values, other / one) : -1;
    return kept(values, other - one);
}

static int64_t follows(const int64_t *line, int64_t count, int64_t ways, int64_t strides) {
    struct values values = {.count = count, .allowed = -1};
    int64_t found;
    memcpy(values.held, line, (size_t)count * sizeof *line);
    ANSWERS(0, elisa_agent_lines_continue(count, ways, strides, (uintptr_t)ask, (uintptr_t)&values, &found, 1));
    return found < 0 ? -1 : values.held[found];
}

int main(void) {
    const int64_t odd[] = {1, 3, 5, 7}, tripled[] = {2, 6, 18}, squares[] = {1, 4, 9, 16}, turns[] = {0, 1, 5, 6, 10, 11};
    REQUIRE(follows(odd, 4, 1, 1) == 9 && follows(tripled, 3, 2, 1) == 54 && follows(squares, 4, 1, 1) == 25);
    REQUIRE(follows(turns, 6, 1, 2) == 15 && follows(odd, 1, 2, 1) == 1 && follows(odd, 0, 2, 1) == -1);
    struct values few = {{1, 3, 5, 7}, 4, 2};
    int64_t found;
    ANSWERS(STOPPED, elisa_agent_lines_continue(4, 1, 1, (uintptr_t)ask, (uintptr_t)&few, &found, 1));
    ANSWERS(MALFORMED, elisa_agent_lines_continue(-1, 1, 1, (uintptr_t)ask, (uintptr_t)&few, &found, 1));
    ANSWERS(SHAPE, elisa_agent_lines_continue(1, 1, 1, 0, 0, &found, 1));

    /* 0 joins 1 and 1 joins 2; 3 joins both 0 and 2. */
    const int64_t ones[] = {0, 1, 3, 3}, twos[] = {1, 2, 0, 2};
    int64_t symbols[8], ends[4], sizes[2];
    ANSWERS(0, elisa_agent_names_join(ones, 4, twos, 4, 0, 2, 5, 100, symbols, 8, ends, 4, sizes, 2));
    REQUIRE(sizes[0] == 4 && sizes[1] == 2 && ends[0] == 2 && ends[1] == 4);
    REQUIRE(symbols[0] == 0 && symbols[1] == 2 && symbols[2] == 5 && symbols[3] == 6);
    ANSWERS(SMALL, elisa_agent_names_join(ones, 4, twos, 4, 0, 2, 5, 100, symbols, 3, ends, 4, sizes, 2));
    ANSWERS(0, elisa_agent_names_join(ones, 4, twos, 4, 0, 9, 5, 100, symbols, 8, ends, 4, sizes, 2));
    REQUIRE(sizes[1] == 0);
    ANSWERS(MALFORMED, elisa_agent_names_join(ones, 4, twos, 3, 0, 2, 5, 100, symbols, 8, ends, 4, sizes, 2));

    /* Five slots with one before the last: two lines of two, in 5 * 3 ways, each line in either order. */
    uintptr_t cutting;
    int64_t cut[5], count = 0, sum = 0;
    ANSWERS(0, elisa_agent_cuts_open(5, 2, &cutting, 1));
    while (elisa_agent_cuts_next(cutting, cut, 5)) {
        int64_t seen = 0;
        for (int place = 0; place < 5; place++) seen |= 1 << cut[place];
        REQUIRE(seen == 31);
        if (count++ == 0) REQUIRE(cut[0] == 1 && cut[1] == 2 && cut[2] == 3 && cut[3] == 4 && cut[4] == 0);
        sum += cut[4];
    }
    REQUIRE(count == 5 * 3 * 4 && sum == 10 * 12 && !elisa_agent_cuts_next(cutting, cut, 5));
    elisa_agent_cuts_close(cutting);
    ANSWERS(0, elisa_agent_cuts_open(4, 2, &cutting, 1));
    REQUIRE(!elisa_agent_cuts_next(cutting, cut, 5));
    elisa_agent_cuts_close(cutting);
    ANSWERS(MALFORMED, elisa_agent_cuts_open(4, 0, &cutting, 1));
    return 0;
}
