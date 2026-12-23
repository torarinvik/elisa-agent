/* Composes a machine through elisa_agent.h alone: whether the ones read so far are even, from short sequences, which
 * must then be right on every sequence of ten symbols. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"

enum { SHAPE = 20, SMALL = 87, LONGEST = 3, WORDS = 14, SYMBOLS = 34, EVEN = 1, ODD = 2, STATES = 2 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

static int64_t parity(unsigned bits) {
    int ones = 0;
    for (; bits; bits &= bits - 1) ones++;
    return ones % 2 ? ODD : EVEN;
}

int main(void) {
    int64_t symbols[SYMBOLS], ends[WORDS], answers[WORDS], moves[3 * SYMBOLS], count, read = 0, words = 0;
    for (int length = 1; length <= LONGEST; length++)
        for (unsigned bits = 0; bits < 1u << length; bits++) {
            for (int place = 0; place < length; place++) symbols[read++] = bits >> place & 1;
            answers[words] = parity(bits);
            ends[words++] = read;
        }
    REQUIRE(read == SYMBOLS && words == WORDS);
    REQUIRE(elisa_agent_machine_compose(symbols, SYMBOLS, ends, WORDS, answers, WORDS, NULL, 0, NULL, 0, NULL, 0, STATES, 20000, moves,
                                        3 * SYMBOLS, &count, 1) == 0);
    REQUIRE(count == 6);
    for (unsigned bits = 0; bits < 1024; bits++) {
        int64_t state = 0;
        for (int place = 0; place < 10; place++) {
            int64_t target = -1;
            for (int64_t move = 0; move < count; move++)
                if (moves[3 * move] == state && moves[3 * move + 1] == (bits >> place & 1)) target = moves[3 * move + 2];
            REQUIRE(target > 0);
            state = target;
        }
        REQUIRE(state == parity(bits));
    }
    REQUIRE(elisa_agent_machine_compose(symbols, SYMBOLS, ends, WORDS, answers, WORDS, NULL, 0, NULL, 0, NULL, 0, STATES, 20000, moves, 3,
                                        &count, 1) == SMALL && count == 6);
    /* A sequence refused the answer that those paid for give it leaves no machine, and so does too small a budget. */
    REQUIRE(elisa_agent_machine_compose(symbols, SYMBOLS, ends, WORDS, answers, WORDS, symbols, 1, ends, 1, answers, 1, STATES, 20000,
                                        moves, 3 * SYMBOLS, &count, 1) == 0 && count == -1);
    REQUIRE(elisa_agent_machine_compose(symbols, SYMBOLS, ends, WORDS, answers, WORDS, NULL, 0, NULL, 0, NULL, 0, STATES, 2, moves,
                                        3 * SYMBOLS, &count, 1) == 0 && count == -1);
    answers[0] = STATES + 1;
    REQUIRE(elisa_agent_machine_compose(symbols, SYMBOLS, ends, WORDS, answers, WORDS, NULL, 0, NULL, 0, NULL, 0, STATES, 20000, moves,
                                        3 * SYMBOLS, &count, 1) == SHAPE);
    answers[0] = EVEN;
    ends[0] = SYMBOLS + 1;
    REQUIRE(elisa_agent_machine_compose(symbols, SYMBOLS, ends, WORDS, answers, WORDS, NULL, 0, NULL, 0, NULL, 0, STATES, 20000, moves,
                                        3 * SYMBOLS, &count, 1) == SHAPE);
    return 0;
}
