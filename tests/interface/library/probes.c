/* Composing probes and reading observations with them, through elisa_agent_searches.h alone. */
#include <math.h>
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SMALL = 87, MALFORMED = 200, STOPPED = 202, SHAPE = 20, UNPLACED = 220, UNLIKE = 221, TOO_LARGE = 222 };
enum { VALUE, SAME, ORDER, STEP, MELD, TURN, SHARE, COUNT, BAG };
enum { ALLOWED = 64 };

static int64_t made(uintptr_t book, int64_t kind, int64_t number, int64_t first, int64_t second) {
    int64_t word[] = {kind, number, first, second}, probe;
    ANSWERS(0, elisa_agent_probes_add(book, word, second >= 0 ? 4 : first >= 0 ? 3 : 2, &probe, 1));
    return probe;
}

static int64_t whole(uintptr_t table, int64_t number) {
    int64_t value;
    ANSWERS(0, elisa_agent_values_whole(table, number, &value, 1));
    return value;
}

static int64_t real(uintptr_t table, double number) {
    int64_t value;
    ANSWERS(0, elisa_agent_values_real(table, number, &value, 1));
    return value;
}

/* What a value is, where it is one of the kind. */
static int64_t shown(uintptr_t table, int64_t value, int64_t kind) {
    int64_t found, number;
    double fraction;
    ANSWERS(0, elisa_agent_values_read(table, value, &found, 1, &number, 1, &fraction, 1));
    REQUIRE(found == kind);
    return kind == 2 ? (int64_t)(fraction * 100) : number;
}

static void books(void) {
    uintptr_t book;
    int64_t word[4], count, probe;
    ANSWERS(0, elisa_agent_probes_open(&book, 1));
    int64_t left = made(book, VALUE, 0, -1, -1), right = made(book, VALUE, 1, -1, -1), same = made(book, SAME, 0, left, right);
    REQUIRE(left == 0 && right == 1 && same == 2 && made(book, SAME, 0, left, right) == same);
    ANSWERS(0, elisa_agent_probes_word(book, same, word, 4, &count, 1));
    REQUIRE(count == 4 && word[0] == SAME && word[1] == 0 && word[2] == left && word[3] == right);
    ANSWERS(SMALL, elisa_agent_probes_word(book, same, word, 3, &count, 1));
    ANSWERS(MALFORMED, elisa_agent_probes_word(book, 3, word, 4, &count, 1));
    const int64_t wrong[][4] = {{9, 0, 0, 1}, {SAME, 1, 0, 1}, {SAME, 0, 0, 3}, {MELD, 8, 0, 1}, {VALUE, 0, 0, 1}, {COUNT, 0, 0, 1}};
    for (int which = 0; which < 6; which++) ANSWERS(MALFORMED, elisa_agent_probes_add(book, wrong[which], 4, &probe, 1));
    ANSWERS(SHAPE, elisa_agent_probes_add(0, word, 4, &probe, 1));
    elisa_agent_probes_close(book);
}

static void values(void) {
    uintptr_t book, table;
    ANSWERS(0, elisa_agent_probes_open(&book, 1));
    ANSWERS(0, elisa_agent_values_open(&table, 1));
    int64_t left = made(book, VALUE, 0, -1, -1), right = made(book, VALUE, 1, -1, -1);
    const int64_t probes[] = {made(book, SAME, 0, left, right), made(book, ORDER, 0, left, right), made(book, STEP, 0, left, right)};
    int64_t readings[3];
    REQUIRE(whole(table, -1) == 2 && whole(table, 0) == 3 && whole(table, 1) == 4);
    ANSWERS(0, elisa_agent_probes_read(book, probes, 3, table, (int64_t[]){whole(table, 3), whole(table, 10)}, 2, readings, 3));
    REQUIRE(readings[0] == 0 && readings[1] == 4 && shown(table, readings[2], 1) == 7);
    ANSWERS(0, elisa_agent_probes_read(book, probes, 3, table, (int64_t[]){real(table, 2.5), real(table, 2.25)}, 2, readings, 3));
    REQUIRE(readings[0] == 0 && readings[1] == 2 && shown(table, readings[2], 2) == -25);
    /* Whole 1, real 1.0 and true are three values, which have neither step nor order. */
    int64_t kinds[][2] = {{4, real(table, 1.0)}, {4, 1}, {1, real(table, 1.0)}};
    for (int pair = 0; pair < 3; pair++) {
        ANSWERS(0, elisa_agent_probes_read(book, probes, 1, table, kinds[pair], 2, readings, 1));
        REQUIRE(readings[0] == 0);
        ANSWERS(UNLIKE, elisa_agent_probes_read(book, probes + 1, 1, table, kinds[pair], 2, readings, 1));
        ANSWERS(UNLIKE, elisa_agent_probes_read(book, probes + 2, 1, table, kinds[pair], 2, readings, 1));
    }
    REQUIRE(real(table, -0.0) == real(table, 0.0) && real(table, NAN) == -1);
    ANSWERS(0, elisa_agent_probes_read(book, probes, 3, table, (int64_t[]){4, -1}, 2, readings, 3));
    REQUIRE(readings[0] == -1 && readings[1] == -1 && readings[2] == -1);
    ANSWERS(UNPLACED, elisa_agent_probes_read(book, probes, 1, table, readings, 1, readings, 1));
    ANSWERS(MALFORMED, elisa_agent_probes_read(book, probes, 1, table, (int64_t[]){1000, 4}, 2, readings, 1));
    ANSWERS(MALFORMED, elisa_agent_probes_read(book, (int64_t[]){99}, 1, table, kinds[0], 2, readings, 1));
    ANSWERS(TOO_LARGE, elisa_agent_probes_read(book, probes + 2, 1, table, (int64_t[]){whole(table, -2), whole(table, INT64_MAX)}, 2, readings, 1));
    ANSWERS(TOO_LARGE, elisa_agent_probes_read(book, probes + 2, 1, table, (int64_t[]){whole(table, 1), whole(table, INT64_MIN)}, 2, readings, 1));
    ANSWERS(0, elisa_agent_probes_read(book, probes + 2, 1, table, (int64_t[]){whole(table, -1), whole(table, INT64_MIN)}, 2, readings, 1));
    REQUIRE(shown(table, readings[0], 1) == INT64_MIN + 1);
    elisa_agent_values_close(table);
    elisa_agent_probes_close(book);
}

static void sets(void) {
    uintptr_t book, table;
    ANSWERS(0, elisa_agent_probes_open(&book, 1));
    ANSWERS(0, elisa_agent_values_open(&table, 1));
    int64_t left = made(book, VALUE, 0, -1, -1), right = made(book, VALUE, 1, -1, -1), seen[2], readings[6], members[8], count;
    ANSWERS(0, elisa_agent_values_members(table, (int64_t[]){3, 1, 3}, 3, seen, 1));
    ANSWERS(0, elisa_agent_values_members(table, (int64_t[]){2, 3}, 2, seen + 1, 1));
    int64_t alone = made(book, MELD, 3, left, right), shared = made(book, MELD, 4, left, right);
    const int64_t probes[] = {alone, shared, made(book, SHARE, 0, left, right), made(book, COUNT, 0, alone, -1), made(book, TURN, 4, left, right),
                              made(book, BAG, 0, left, right)};
    ANSWERS(0, elisa_agent_probes_read(book, probes, 6, table, seen, 2, readings, 6));
    ANSWERS(0, elisa_agent_values_read_members(table, readings[0], members, 8, &count, 1));
    REQUIRE(count == 2 && members[0] == 1 && members[1] == 2 && shown(table, readings[1], 3) == 1 && readings[2] == 1);
    REQUIRE(shown(table, readings[3], 1) == 2 && shown(table, readings[4], 3) == 0 && shown(table, readings[5], 4) == 2);
    ANSWERS(SMALL, elisa_agent_values_read_members(table, readings[0], members, 1, &count, 1));
    ANSWERS(UNLIKE, elisa_agent_values_read_members(table, 4, members, 8, &count, 1));
    ANSWERS(UNLIKE, elisa_agent_probes_read(book, probes + 1, 1, table, (int64_t[]){seen[0], 4}, 2, readings, 1));
    /* 0 and 1 are carried onto 1 and 2 by one turn of a ring of four. */
    ANSWERS(0, elisa_agent_values_members(table, (int64_t[]){0, 1}, 2, seen, 1));
    ANSWERS(0, elisa_agent_values_members(table, (int64_t[]){1, 2}, 2, seen + 1, 1));
    ANSWERS(0, elisa_agent_probes_read(book, probes + 4, 1, table, seen, 2, readings, 1));
    ANSWERS(0, elisa_agent_values_read_members(table, readings[0], members, 8, &count, 1));
    REQUIRE(count == 1 && members[0] == 1);
    elisa_agent_values_close(table);
    elisa_agent_probes_close(book);
}

static void composing(void) {
    uintptr_t book;
    int64_t found[ALLOWED], more[ALLOWED], count, sizes[3], word[4], size;
    ANSWERS(0, elisa_agent_probes_open(&book, 1));
    ANSWERS(0, elisa_agent_probes_pool(book, (int64_t[]){0, 1, 2, 3, 4}, 5, (int64_t[]){3, 5}, 2, (uint8_t[]){1, 0}, 2, found, ALLOWED, &count, 1));
    REQUIRE(count == 3 + 1 + 3);
    ANSWERS(SMALL, elisa_agent_probes_pool(book, (int64_t[]){0, 1, 2}, 3, (int64_t[]){3}, 1, (uint8_t[]){1}, 1, found, 5, &count, 1));
    REQUIRE(count == 6);
    ANSWERS(MALFORMED, elisa_agent_probes_pool(book, (int64_t[]){0, 1}, 2, (int64_t[]){3}, 1, (uint8_t[]){1}, 1, found, 5, &count, 1));
    ANSWERS(MALFORMED, elisa_agent_probes_pool(book, (int64_t[]){0, -1}, 2, (int64_t[]){2}, 1, (uint8_t[]){1}, 1, found, 5, &count, 1));
    /* In a square, the two steps across, those down, and none aslant. */
    const int64_t square[] = {0, 0, 0, 1, 1, 0, 1, 1};
    ANSWERS(0, elisa_agent_probes_analogies(book, square, 8, 2, 0, 0, -1, found, ALLOWED, &count, 1));
    REQUIRE(count == 2);
    ANSWERS(0, elisa_agent_probes_word(book, found[0], word, 4, &size, 1));
    REQUIRE(word[0] == SAME);
    ANSWERS(0, elisa_agent_probes_moved(book, found, 2, (int64_t[]){0, 2, 1, 3}, 4, 4, more, ALLOWED, &count, 1));
    REQUIRE(count == 2 && more[0] == found[1] && more[1] == found[0]);
    ANSWERS(UNPLACED, elisa_agent_probes_moved(book, found, 2, (int64_t[]){0, 2, -1, 3}, 4, 4, more, ALLOWED, &count, 1));
    ANSWERS(0, elisa_agent_probes_lifted(book, found, 2, square, 8, 2, more, ALLOWED, &count, 1));
    ANSWERS(0, elisa_agent_probes_agreeing(book, found, 2, (int64_t[]){2}, 1, more, ALLOWED, &count, 1));
    REQUIRE(count == 1);
    ANSWERS(MALFORMED, elisa_agent_probes_analogies(book, square, 8, 0, 0, 0, -1, found, ALLOWED, &count, 1));
    ANSWERS(MALFORMED, elisa_agent_probes_analogies(book, square, 7, 2, 0, 0, -1, found, ALLOWED, &count, 1));
    ANSWERS(TOO_LARGE, elisa_agent_probes_analogies(book, (int64_t[]){0, INT64_MAX}, 2, 1, 0, 0, -1, found, ALLOWED, &count, 1));
    ANSWERS(0, elisa_agent_probes_lines(book, (int64_t[]){0, 1, 2}, 3, 2, found, ALLOWED, &count, 1));
    REQUIRE(count == 5);
    ANSWERS(MALFORMED, elisa_agent_probes_lines(book, (int64_t[]){0, 1, 2}, 3, 3, found, ALLOWED, &count, 1));
    ANSWERS(0, elisa_agent_probes_told(book, (int64_t[]){0, 1, 2}, 3, 1, 0, found, ALLOWED, sizes, 3));
    REQUIRE(sizes[0] > 0 && sizes[1] > 0 && sizes[2] > 0);
    ANSWERS(MALFORMED, elisa_agent_probes_told(book, (int64_t[]){0}, 1, 1, 0, found, ALLOWED, sizes, 3));

    /* The second is the first and three more in every good case. */
    double numbers[120];
    uint8_t good[60];
    for (int row = 0; row < 60; row++) {
        good[row] = row % 2 == 0;
        numbers[2 * row] = row % 7;
        numbers[2 * row + 1] = good[row] ? numbers[2 * row] : numbers[2 * row] + 1 + row % 5;
    }
    ElisaAgentFindingRule rule = {.margin = 2, .most = 40, .deep = 1};
    ANSWERS(0, elisa_agent_probes_found(book, (int64_t[]){0, 1}, 2, numbers, 120, good, 60, &rule, found, ALLOWED, &count, 1));
    REQUIRE(count == 1 && found[0] == made(book, SAME, 0, made(book, VALUE, 0, -1, -1), made(book, VALUE, 1, -1, -1)));
    ANSWERS(MALFORMED, elisa_agent_probes_found(book, (int64_t[]){0, 1}, 2, numbers, 119, good, 60, &rule, found, ALLOWED, &count, 1));
    elisa_agent_probes_close(book);
}

/* A caller with numbers of its own, whose readings are numbered by what they are. `allowed` more may be asked for. */
struct asked { const int64_t *seen; int64_t allowed; };

static int64_t numbered(int64_t number) { return number >= -1 && number <= 1 ? number + 3 : number + 100; }

static int64_t number_of(int64_t reading) { return reading < 5 ? reading - 3 : reading - 100; }

static int64_t answer(uintptr_t context, int64_t kind, int64_t number, const int64_t *readings, size_t count) {
    struct asked *asked = (struct asked *)context;
    int64_t bag = 1 << 20;
    if (asked->allowed-- == 0) return -2;
    REQUIRE(count == (kind == VALUE ? 0 : 2) || kind == BAG);
    if (kind == VALUE) return numbered(asked->seen[number]);
    if (kind == SAME) return readings[0] == readings[1];
    if (kind == BAG) {
        for (size_t place = 0; place < count; place++) bag |= 1 << (number_of(readings[place]) + 10);
        return bag;
    }
    REQUIRE(kind == ORDER || kind == STEP);
    int64_t first = number_of(readings[0]), second = number_of(readings[1]);
    return kind == STEP ? numbered(second - first) : (second > first) - (second < first);
}

static void lines(void) {
    uintptr_t book, table, held;
    int64_t counts[3], asked_counts[3], kept[2], seen[9];
    /* Every line goes up by its own first number, and then the last does not. */
    const int64_t slots[] = {0, 1, 2, 3, 4, 5, 6, 7, 8};
    int64_t numbers[] = {1, 2, 3, 2, 4, 6, 3, 6, 9};
    ANSWERS(0, elisa_agent_probes_open(&book, 1));
    ANSWERS(0, elisa_agent_values_open(&table, 1));
    ANSWERS(0, elisa_agent_lines_open(book, slots, 9, 3, 0, 0, &held, 1));
    for (int spoilt = 0; spoilt < 2; spoilt++) {
        numbers[8] += spoilt;
        for (int slot = 0; slot < 9; slot++) seen[slot] = whole(table, numbers[slot]);
        ANSWERS(0, elisa_agent_lines_kept(book, held, table, seen, 9, counts, 3));
        struct asked caller = {numbers, -1};
        ANSWERS(0, elisa_agent_lines_ask(book, held, (uintptr_t)answer, (uintptr_t)&caller, asked_counts, 3));
        for (int group = 0; group < 3; group++) REQUIRE(counts[group] == asked_counts[group]);
        kept[spoilt] = counts[0];
    }
    REQUIRE(kept[0] > kept[1]);
    ANSWERS(UNPLACED, elisa_agent_lines_kept(book, held, table, seen, 8, counts, 3));
    elisa_agent_lines_close(held);
    ANSWERS(MALFORMED, elisa_agent_lines_open(book, slots, 9, 2, 0, 0, &held, 1));
    ANSWERS(MALFORMED, elisa_agent_lines_open(book, slots, 9, 0, 0, 0, &held, 1));
    elisa_agent_values_close(table);

    /* The same through a caller that has the observation. */
    int64_t left = made(book, VALUE, 0, -1, -1), right = made(book, VALUE, 1, -1, -1), readings[3];
    const int64_t probes[] = {made(book, SAME, 0, left, right), made(book, ORDER, 0, left, right), made(book, STEP, 0, left, right)};
    struct asked asked = {numbers, -1};
    ANSWERS(0, elisa_agent_probes_ask(book, probes, 3, (uintptr_t)answer, (uintptr_t)&asked, readings, 3));
    REQUIRE(readings[0] == 0 && readings[1] == 4 && readings[2] == numbered(1));
    asked.allowed = 3;
    ANSWERS(STOPPED, elisa_agent_probes_ask(book, probes, 3, (uintptr_t)answer, (uintptr_t)&asked, readings, 3));
    ANSWERS(SHAPE, elisa_agent_probes_ask(book, probes, 3, 0, 0, readings, 3));
    ANSWERS(0, elisa_agent_lines_open(book, slots, 4, 2, 0, 0, &held, 1));
    asked.allowed = 0;
    ANSWERS(STOPPED, elisa_agent_lines_ask(book, held, (uintptr_t)answer, (uintptr_t)&asked, counts, 3));
    elisa_agent_lines_close(held);
    elisa_agent_probes_close(book);
}

int main(void) {
    books();
    values();
    sets();
    composing();
    lines();
    int64_t before = most_held();
    for (int round = 0; round < 3000; round++) {
        values();
        sets();
        lines();
    }
    REQUIRE(most_held() - before < 1 << 20);
    return 0;
}
