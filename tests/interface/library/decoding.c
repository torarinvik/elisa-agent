/* Decodes sequences through elisa_agent_decoding.h, in one call and step by step, and compares with a count of all sequences. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_decoding.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 120, NOT_FINITE = 121, NO_MASS = 125, REJECTED = 126, UNCERTIFIED = 128, EMPTY = 129 };
enum { LENGTH = 7, WIDTH = 3, CELLS = LENGTH * WIDTH, SEQUENCES = 2187 };
/* A whole array as the two arguments a view takes. */
#define ALL(array) (array), sizeof(array) / sizeof *(array)
#define NEAR(left, right) (fabs((left) - (right)) < 1e-9)

static const int64_t alphabet[WIDTH] = {0, 1, 2};

static double uniform(void) {
    static uint64_t state = 0x9e3779b97f4a7c15u;
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return (double)(state >> 11) / 9007199254740992.0;
}

/* One row of log probabilities, in which class LIKELY stands out. */
static void draw(double *row, int likely) {
    double total = 0;
    for (int j = 0; j < WIDTH; j++) total += row[j] = uniform() + (j == likely ? 8 : 0.01);
    for (int j = 0; j < WIDTH; j++) row[j] = log(row[j] / total);
}

/* Rows near the term 2 1 0 2 0 1 0. */
static void draw_all(double *rows) {
    static const int term[LENGTH] = {2, 1, 0, 2, 0, 1, 0};
    for (int k = 0; k < LENGTH; k++) draw(rows + k * WIDTH, term[k]);
}

static int is_term(const int64_t *arities) {
    int64_t pending = 1;
    for (int k = 0; k < LENGTH; k++) {
        if (pending == 0) return 0;
        pending += arities[k] - 1;
    }
    return pending == 0;
}

/* Everything there is to know of the rows, found by going through all sequences that ACCEPTED takes. */
struct truth {
    double total, best, shares[CELLS];
    int64_t arities[LENGTH];
};

static struct truth counted(const double *rows, int (*accepted)(const int64_t *)) {
    struct truth truth = {.total = 0, .best = 0};
    for (int number = 0; number < SEQUENCES; number++) {
        int64_t arities[LENGTH];
        double weight = 1;
        for (int k = 0, rest = number; k < LENGTH; k++, rest /= WIDTH) weight *= exp(rows[k * WIDTH + (arities[k] = rest % WIDTH)]);
        if (!accepted(arities)) continue;
        truth.total += weight;
        for (int k = 0; k < LENGTH; k++) truth.shares[k * WIDTH + arities[k]] += weight;
        if (weight > truth.best) {
            truth.best = weight;
            memcpy(truth.arities, arities, sizeof arities);
        }
    }
    for (int cell = 0; cell < CELLS; cell++) truth.shares[cell] /= truth.total;
    return truth;
}

static void in_one_call(void) {
    double rows[2 * CELLS], shares[2 * CELLS], log_total, numbers[1], chance, weight, totals[2];
    int64_t arities[2 * LENGTH], counts[3], statuses[2];
    for (int round = 0; round < 50; round++) {
        draw_all(rows);
        struct truth truth = counted(rows, is_term);
        ANSWERS(0, elisa_agent_terms_decode(rows, CELLS, ALL(alphabet), arities, LENGTH, shares, CELLS, &log_total, 1));
        REQUIRE(NEAR(log_total, log(truth.total)) && memcmp(arities, truth.arities, sizeof truth.arities) == 0);
        for (int cell = 0; cell < CELLS; cell++) REQUIRE(NEAR(shares[cell], truth.shares[cell]));
        ANSWERS(0, elisa_agent_terms_risk(rows, CELLS, ALL(alphabet), arities, LENGTH, &chance, 1));
        REQUIRE(NEAR(chance, 1 - truth.best / truth.total));
        ANSWERS(0, elisa_agent_terms_weight(rows, CELLS, ALL(alphabet), arities, LENGTH, &weight, 1));
        REQUIRE(NEAR(weight, log(truth.best)));
        ANSWERS(0, elisa_agent_terms_decode_banded(rows, CELLS, ALL(alphabet), 1e-3, arities, LENGTH, numbers, 1, ALL(counts)));
        REQUIRE(numbers[0] >= chance - 1e-12 && numbers[0] <= chance + 1e-3 && counts[1] >= 1);
        REQUIRE(!counts[0] || memcmp(arities, truth.arities, sizeof truth.arities) == 0);
    }
    /* Two sequences at once, of which the second has no term: its only symbol wants a subterm. */
    const int64_t row_ends[2] = {LENGTH, LENGTH + 1};
    rows[CELLS] = rows[CELLS + 2] = -INFINITY;
    rows[CELLS + 1] = 0;
    ANSWERS(0, elisa_agent_terms_decode_many(rows, CELLS + WIDTH, ALL(row_ends), ALL(alphabet), ALL(statuses), ALL(totals), arities, LENGTH + 1, shares, CELLS + WIDTH));
    REQUIRE(statuses[0] == 0 && statuses[1] == 1 && NEAR(totals[0], log(counted(rows, is_term).total)));
    ANSWERS(EMPTY, elisa_agent_terms_decode(rows + CELLS, WIDTH, ALL(alphabet), arities, 1, NULL, 0, &log_total, 1));

    /* Weights far beyond what a sum can hold apart are taken off each row, and leave the shares as they were. */
    const double lifted[3 * WIDTH] = {1e15, 1e15, 1e15 + 1, -1e15, -1e15, -INFINITY, 0, 0, 0};
    ANSWERS(0, elisa_agent_terms_decode(lifted, 9, ALL(alphabet), arities, 3, shares, 9, &log_total, 1));
    REQUIRE(NEAR(shares[2], exp(1) / (exp(1) + 1)) && arities[0] == 2);
    const double endless[2 * WIDTH] = {0, 1e308, 0, 1e308, 0, 0};
    ANSWERS(NOT_FINITE, elisa_agent_terms_decode(endless, 6, ALL(alphabet), arities, 2, NULL, 0, &log_total, 1));

    const int64_t twice[WIDTH] = {0, 1, 1}, no_term[LENGTH] = {1, 1, 1, 1, 1, 1, 1};
    ANSWERS(MALFORMED, elisa_agent_terms_decode(rows, CELLS, ALL(twice), arities, LENGTH, NULL, 0, &log_total, 1));
    ANSWERS(SHAPE, elisa_agent_terms_decode(rows, CELLS - 1, ALL(alphabet), arities, LENGTH, NULL, 0, &log_total, 1));
    ANSWERS(REJECTED, elisa_agent_terms_weight(rows, CELLS, ALL(alphabet), ALL(no_term), &weight, 1));
}

static void parsed(void) {
    const int64_t arities[5] = {3, 0, 1, 0, 0}, wanted[4] = {1, 2, 4, 3};
    int64_t offsets[6], children[4];
    ANSWERS(0, elisa_agent_terms_children(ALL(arities), ALL(offsets), ALL(children)));
    REQUIRE(offsets[0] == 0 && offsets[1] == 3 && offsets[2] == 3 && offsets[3] == 4 && offsets[5] == 4);
    REQUIRE(memcmp(children, wanted, sizeof wanted) == 0);
    ANSWERS(REJECTED, elisa_agent_terms_children(arities, 3, offsets, 4, children, 2));
}

static void step_by_step(void) {
    double rows[CELLS], scores[2], log_weight, numbers[1], bound, chance;
    int64_t arities[LENGTH], counts[3];
    uintptr_t cursor, band;
    draw_all(rows);
    ANSWERS(0, elisa_agent_term_cursor_open(rows, CELLS, ALL(alphabet), NULL, 0, 0, &cursor, 1));
    ANSWERS(0, elisa_agent_term_band_open(rows, CELLS, ALL(alphabet), 1e-4, &band, 1));
    static const int64_t term[LENGTH] = {2, 1, 0, 2, 0, 1, 0};
    ANSWERS(UNCERTIFIED, elisa_agent_term_band_risk(band, ALL(term), &chance, 1));
    for (int step = 0; step < 200; step++) {
        const int k = (int)(uniform() * LENGTH);
        double row[WIDTH];
        draw(row, (int)(uniform() * WIDTH));
        /* Weigh the row before it is kept, and find the cursor as it was. */
        ANSWERS(0, elisa_agent_term_cursor_scores(cursor, k, ALL(row), ALL(scores)));
        const double weighed = scores[0];
        ANSWERS(0, elisa_agent_term_cursor_scores(cursor, k, rows + k * WIDTH, WIDTH, ALL(scores)));
        REQUIRE(NEAR(scores[0], log(counted(rows, is_term).total)));
        ANSWERS(0, elisa_agent_term_cursor_climb(cursor, k, ALL(row), ALL(scores)));
        REQUIRE(scores[0] == weighed);
        memcpy(rows + k * WIDTH, row, sizeof row);
        struct truth truth = counted(rows, is_term);
        REQUIRE(NEAR(scores[0], log(truth.total)) && NEAR(scores[1], log(truth.best)));
        ANSWERS(0, elisa_agent_term_cursor_best(cursor, k, ALL(arities), &log_weight, 1));
        REQUIRE(NEAR(log_weight, log(truth.best)) && memcmp(arities, truth.arities, sizeof arities) == 0);

        ANSWERS(0, elisa_agent_term_band_climb(band, k, ALL(row), ALL(arities), ALL(numbers), ALL(counts)));
        REQUIRE(counts[0] == 1 && memcmp(arities, truth.arities, sizeof arities) == 0);
        REQUIRE(numbers[0] >= 1 - truth.best / truth.total - 1e-12 && numbers[0] <= 1 - truth.best / truth.total + 2e-4);
        ANSWERS(0, elisa_agent_term_band_risk(band, ALL(arities), &chance, 1));
        REQUIRE(NEAR(chance, numbers[0]));
        ANSWERS(0, elisa_agent_term_band_bound(band, k, NULL, 0, &bound, 1));
        REQUIRE(bound >= log(truth.total) - 1e-12 && bound <= log(truth.total) + 2e-4);
    }
    ANSWERS(SHAPE, elisa_agent_term_cursor_scores(cursor, LENGTH, rows, WIDTH, ALL(scores)));
    elisa_agent_term_cursor_close(cursor);
    elisa_agent_term_band_close(band);
}

/* Trees of at most two edges in height, by their arities in prefix order. */
static int64_t below(const int64_t *arities, int64_t *place, int64_t height) {
    if (*place >= LENGTH) return 0;
    const int64_t arity = arities[(*place)++];
    if (arity > 0 && height == 0) return 0;
    for (int64_t child = 0; child < arity; child++)
        if (!below(arities, place, height - 1)) return 0;
    return 1;
}
static int is_low(const int64_t *arities) {
    int64_t place = 0;
    return below(arities, &place, 2) && place == LENGTH;
}

static void under_automata(void) {
    double rows[CELLS], shares[CELLS], log_total, alone, chance, weight, numbers[3];
    int64_t arities[LENGTH], again[LENGTH], sizes[2], start;
    uintptr_t terms, low, tilted, partition;
    ANSWERS(0, elisa_agent_automaton_shape(0, LENGTH, &terms, 1));
    ANSWERS(0, elisa_agent_automaton_shape(2, 2, &low, 1));
    ANSWERS(EMPTY, elisa_agent_automaton_shape(1, 6, &tilted, 1));
    ANSWERS(0, elisa_agent_automaton_size(terms, ALL(sizes)));
    REQUIRE(sizes[0] == LENGTH + 2 && sizes[1] == WIDTH);
    ANSWERS(0, elisa_agent_partition_open(terms, &partition, 1));
    draw_all(rows);
    for (int round = 0; round < 50; round++) {
        const int k = (int)(uniform() * LENGTH);
        draw(rows + k * WIDTH, (int)(uniform() * WIDTH));
        const uintptr_t automata[2] = {terms, low};
        struct truth truths[2] = {counted(rows, is_term), counted(rows, is_low)};
        for (int which = 0; which < 2; which++) {
            ANSWERS(0, elisa_agent_automaton_decode(automata[which], ALL(rows), ALL(arities), ALL(shares), &log_total, 1));
            REQUIRE(NEAR(log_total, log(truths[which].total)) && memcmp(arities, truths[which].arities, sizeof arities) == 0);
            for (int cell = 0; cell < CELLS; cell++) REQUIRE(NEAR(shares[cell], truths[which].shares[cell]));
            ANSWERS(0, elisa_agent_automaton_best(automata[which], ALL(rows), ALL(again)));
            REQUIRE(memcmp(arities, again, sizeof arities) == 0);
            ANSWERS(0, elisa_agent_automaton_total(automata[which], ALL(rows), &alone, 1));
            REQUIRE(NEAR(alone, log_total));
            ANSWERS(0, elisa_agent_automaton_risk(automata[which], ALL(rows), ALL(arities), &chance, 1));
            REQUIRE(NEAR(chance, 1 - truths[which].best / truths[which].total));
        }
        /* Summed anew only from the row that changed, once the first call has filled the partition. */
        ANSWERS(0, elisa_agent_partition_risk(partition, ALL(rows), truths[0].arities, LENGTH, ALL(numbers), &start, 1));
        REQUIRE(NEAR(numbers[0], 1 - truths[0].best / truths[0].total) && start <= k);
        ANSWERS(0, elisa_agent_partition_risk(partition, ALL(rows), truths[0].arities, LENGTH, ALL(numbers), &start, 1));
        REQUIRE(start == LENGTH && NEAR(numbers[1], log(truths[0].best)));
    }
    /* Twice the weight for each branching: a term of seven symbols weighs four or eight times as much. */
    const double factors[WIDTH] = {0, 0, log(2)};
    const int64_t term[LENGTH] = {2, 1, 0, 2, 0, 1, 0}, no_term[LENGTH] = {0, 0, 0, 0, 0, 0, 0};
    ANSWERS(0, elisa_agent_automaton_tilt(terms, ALL(factors), &tilted, 1));
    ANSWERS(0, elisa_agent_automaton_weight(tilted, ALL(term), &weight, 1));
    REQUIRE(NEAR(weight, 2 * log(2)));
    ANSWERS(0, elisa_agent_automaton_weight(tilted, ALL(no_term), &weight, 1));
    REQUIRE(weight == -INFINITY);
    elisa_agent_partition_close(partition);
    elisa_agent_automaton_close(terms);
    elisa_agent_automaton_close(low);
    elisa_agent_automaton_close(tilted);

    /* An automaton of the caller's own: any number of ones, then a zero. */
    const int64_t steps[4] = {1, 0, -1, -1}, pair[2] = {0, 1};
    const double free_edges[4] = {0, 0, 0, 0}, last[2] = {-INFINITY, 0}, even[4] = {log(0.5), log(0.5), log(0.5), log(0.5)}, base[4] = {log(0.5), log(0.5), log(0.25), log(0.75)};
    ANSWERS(0, elisa_agent_automaton_open(ALL(pair), ALL(steps), ALL(free_edges), ALL(last), 0, &tilted, 1));
    ANSWERS(0, elisa_agent_automaton_evidence(tilted, ALL(base), ALL(even), &weight, 1));
    REQUIRE(NEAR(weight, log(0.5)));
    elisa_agent_automaton_close(tilted);
    const int64_t astray[4] = {2, 0, -1, -1};
    ANSWERS(MALFORMED, elisa_agent_automaton_open(ALL(pair), ALL(astray), ALL(free_edges), ALL(last), 0, &tilted, 1));
}

static void chosen_by_evidence(void) {
    const double base[WIDTH] = {log(0.5), log(0.25), log(0.25)};
    double rows[CELLS], total, scores[3], tolerance, wanted[2] = {0, 0}, numbers[2];
    int64_t counts[2];
    uintptr_t selection, automata[2];
    ANSWERS(0, elisa_agent_automaton_shape(0, LENGTH, &automata[0], 1));
    ANSWERS(0, elisa_agent_automaton_shape(2, 2, &automata[1], 1));
    ANSWERS(0, elisa_agent_selection_open(ALL(base), ALL(alphabet), 3, 0, 0, 0, &selection, 1));
    ANSWERS(NO_MASS, elisa_agent_selection_finish(selection, ALL(counts), ALL(scores), &tolerance, 1));
    double plain[CELLS];
    for (int cell = 0; cell < CELLS; cell++) plain[cell] = base[cell % WIDTH];
    for (int round = 0; round < 20; round++) {
        draw_all(rows);
        ANSWERS(0, elisa_agent_selection_observe(selection, ALL(rows)));
        for (int which = 0; which < 2; which++) {
            ANSWERS(0, elisa_agent_selection_score(selection, which, automata[which], &total, 1));
            ANSWERS(0, elisa_agent_automaton_evidence(automata[which], ALL(rows), ALL(plain), &numbers[which], 1));
            wanted[which] += numbers[which];
            REQUIRE(NEAR(total, wanted[which]));
        }
        ANSWERS(0, elisa_agent_selection_score(selection, 2, 0, &total, 1));
        REQUIRE(total == -INFINITY);
    }
    ANSWERS(0, elisa_agent_selection_finish(selection, ALL(counts), ALL(scores), &tolerance, 1));
    REQUIRE(counts[0] == (wanted[1] > wanted[0]) && counts[1] == 20 && NEAR(scores[0], wanted[0]) && tolerance == 0);
    elisa_agent_selection_close(selection);

    /* Clipped, a candidate without an automaton scores the least there is, and the error follows from the rule. */
    ANSWERS(0, elisa_agent_selection_open(ALL(base), ALL(alphabet), 2, 0, 0.5, 0.1, &selection, 1));
    ANSWERS(0, elisa_agent_selection_observe(selection, ALL(rows)));
    ANSWERS(0, elisa_agent_selection_score(selection, 0, 0, &total, 1));
    REQUIRE(total == -0.5);
    ANSWERS(0, elisa_agent_selection_score(selection, 1, automata[0], &total, 1));
    ANSWERS(0, elisa_agent_selection_finish(selection, ALL(counts), scores, 2, &tolerance, 1));
    REQUIRE(counts[0] == 0 && NEAR(tolerance, 0.5 * sqrt(2 * log(2 * 2 / 0.1))));
    elisa_agent_selection_close(selection);
    ANSWERS(MALFORMED, elisa_agent_selection_open(ALL(base), ALL(alphabet), 2, 0, 0.5, 1.5, &selection, 1));
    elisa_agent_automaton_close(automata[0]);
    elisa_agent_automaton_close(automata[1]);
}

/* Classes of arities 1, 0, 2, 0 and 1, read as a term from scores that change a position at a time. */
enum { CLASSES = 5, SCORES = LENGTH * CLASSES };
static const int64_t class_arities[CLASSES] = {1, 0, 2, 0, 1};

/* The log weight of each arity at each position. */
static void gathered(const double *scores, double *rows) {
    for (int cell = 0; cell < CELLS; cell++) rows[cell] = 0;
    for (int place = 0; place < SCORES; place++) rows[place / CLASSES * WIDTH + class_arities[place % CLASSES]] += scores[place];
    for (int cell = 0; cell < CELLS; cell++) rows[cell] = log(rows[cell]);
}

/* The best class of the wanted arity at each position. */
static void best_classes(const double *scores, const int64_t *arities, int64_t *classes) {
    for (int k = 0; k < LENGTH; k++) {
        classes[k] = -1;
        for (int c = 0; c < CLASSES; c++)
            if (class_arities[c] == arities[k] && (classes[k] < 0 || scores[k * CLASSES + c] > scores[k * CLASSES + classes[k]])) classes[k] = c;
    }
}

static void read_as_terms(void) {
    double scores[SCORES], ranks[SCORES], rows[CELLS], shares[LENGTH], risk;
    int64_t classes[LENGTH], wanted[LENGTH];
    uintptr_t low, readers[3], corrections[3];
    ANSWERS(0, elisa_agent_automaton_shape(2, 2, &low, 1));
    ANSWERS(0, elisa_agent_reader_open(ALL(class_arities), 0, 0, &readers[0], 1));
    ANSWERS(0, elisa_agent_reader_open(ALL(class_arities), 0, low, &readers[1], 1));
    ANSWERS(0, elisa_agent_reader_open(ALL(class_arities), 1e-6, 0, &readers[2], 1));
    ANSWERS(0, elisa_agent_correction_open(ALL(alphabet), 0, 0, &corrections[0], 1));
    ANSWERS(0, elisa_agent_correction_open(ALL(alphabet), 0, low, &corrections[1], 1));
    ANSWERS(0, elisa_agent_correction_open(ALL(alphabet), 1e-6, 0, &corrections[2], 1));
    /* Readers and corrections keep an automaton of their own. */
    elisa_agent_automaton_close(low);
    for (int place = 0; place < SCORES; place++) scores[place] = uniform(), ranks[place] = uniform();
    for (int step = 0; step < 200; step++) {
        const int k = (int)(uniform() * LENGTH);
        for (int c = 0; c < CLASSES; c++) scores[k * CLASSES + c] = uniform() * uniform();
        gathered(scores, rows);
        /* Scores that are refused leave nothing behind that a later reading could mistake for its own. */
        if (step % 10 == 0) {
            double broken[SCORES];
            for (int place = 0; place < SCORES; place++) broken[place] = uniform();
            broken[SCORES - 1] = NAN;
            for (int which = 0; which < 3; which++) ANSWERS(MALFORMED, elisa_agent_reader_read(readers[which], ALL(broken), NULL, 0, ALL(classes)));
        }
        for (int which = 0; which < 3; which++) {
            const struct truth truth = counted(rows, which == 1 ? is_low : is_term);
            best_classes(scores, truth.arities, wanted);
            ANSWERS(0, elisa_agent_reader_read(readers[which], ALL(scores), NULL, 0, ALL(classes)));
            REQUIRE(memcmp(classes, wanted, sizeof wanted) == 0);
            /* Ranks of the caller's own decide among the classes of an arity, not which arity it is. */
            best_classes(ranks, truth.arities, wanted);
            ANSWERS(0, elisa_agent_reader_read(readers[which], ALL(scores), ALL(ranks), ALL(classes)));
            REQUIRE(memcmp(classes, wanted, sizeof wanted) == 0);
            ANSWERS(0, elisa_agent_correction_account(corrections[which], ALL(rows), truth.arities, LENGTH, ALL(shares), &risk, 1));
            const double chance = 1 - truth.best / truth.total;
            REQUIRE(risk >= chance - 1e-12 && risk <= chance + (which == 2 ? 1e-5 : 1e-12));
            double total = 0;
            for (int place = 0; place < LENGTH; place++) total += shares[place];
            REQUIRE(NEAR(total, risk));
        }
    }
    /* Where only ones can be read there is no term, and each position reads its best class alone. */
    for (int place = 0; place < SCORES; place++) scores[place] = class_arities[place % CLASSES] == 1;
    gathered(scores, rows);
    for (int which = 0; which < 3; which++) {
        ANSWERS(EMPTY, elisa_agent_reader_read(readers[which], ALL(scores), NULL, 0, ALL(classes)));
        for (int k = 0; k < LENGTH; k++) REQUIRE(classes[k] == 0);
        ANSWERS(EMPTY, elisa_agent_correction_account(corrections[which], ALL(rows), ALL(classes), ALL(shares), &risk, 1));
        ANSWERS(SHAPE, elisa_agent_reader_read(readers[which], scores, SCORES - 1, NULL, 0, ALL(classes)));
        elisa_agent_reader_close(readers[which]);
        elisa_agent_correction_close(corrections[which]);
    }
    const double left[2] = {1, 0}, right[2] = {1e-17, 0.25};
    double sums[2];
    ANSWERS(0, elisa_agent_risks_add(ALL(left), ALL(right), ALL(sums)));
    REQUIRE(sums[0] > 1 && sums[1] == 0.25);
    ANSWERS(MALFORMED, elisa_agent_reader_open(ALL(class_arities), 1, 0, &readers[0], 1));
    ANSWERS(SHAPE, elisa_agent_correction_account(0, ALL(rows), ALL(classes), ALL(shares), &risk, 1));
}

/* An expert read through temperatures that are fitted to four cases, in which class 2 was never right. */
static void calibrated(void) {
    const double weights[WIDTH] = {0.6, 0.3, 0.1};
    const int64_t labels[4] = {0, 0, 1, 0}, bad[4] = {0, 0, 3, 0}, classes[WIDTH] = {0, 2, 1}, sizes[2] = {2, 1};
    double logs[4 * WIDTH], chances[WIDTH], shares[8], risks[4], wanted[8] = {1}, back[4 * WIDTH], found, risk, moved;
    uintptr_t plain, fitted, other;
    ANSWERS(0, elisa_agent_rung_open(&plain, 1));
    ANSWERS(0, elisa_agent_rung_read(plain, ALL(weights), ALL(classes), ALL(sizes), 1, logs, WIDTH, ALL(chances), &risk, 1));
    REQUIRE(NEAR(logs[1], log(0.3)) && NEAR(chances[0], 0.6) && NEAR(risk, 0.3));
    for (int place = WIDTH; place < 4 * WIDTH; place++) logs[place] = logs[place % WIDTH];
    ANSWERS(40, elisa_agent_rung_fit(ALL(logs), WIDTH, ALL(bad), &fitted, 1));
    ANSWERS(SHAPE, elisa_agent_rung_fit(ALL(logs), WIDTH, labels, 3, &fitted, 1));
    ANSWERS(0, elisa_agent_rung_fit(ALL(logs), WIDTH, ALL(labels), &fitted, 1));
    ANSWERS(0, elisa_agent_rung_temperature(fitted, NULL, 0, NULL, 0, &found, 1));
    REQUIRE(found > 0.1 && found < 1);
    ANSWERS(0, elisa_agent_rung_temperature(fitted, &classes[1], 1, &sizes[1], 1, &found, 1));
    REQUIRE(found == 1);
    ANSWERS(40, elisa_agent_rung_temperature(fitted, (const int64_t[]){0, 0}, 2, (const int64_t[]){1, 1}, 2, &found, 1));
    ANSWERS(SHAPE, elisa_agent_rung_temperature(fitted, ALL(classes), sizes, 1, &found, 1));
    ANSWERS(0, elisa_agent_rung_observe(fitted, logs, WIDTH, WIDTH, &classes[1], 1, &other, 1));
    ANSWERS(247, elisa_agent_rung_temperature(other, (const int64_t[]){0, 1}, 2, (const int64_t[]){1, 1}, 2, &found, 1));
    ANSWERS(40, elisa_agent_rung_state(other, ALL(classes), ALL(sizes), 0));
    ANSWERS(0, elisa_agent_rung_state(other, ALL(classes), ALL(sizes), 2));
    ANSWERS(0, elisa_agent_rung_shares(other, ALL(logs), WIDTH, ALL(classes), ALL(sizes), 0, ALL(shares)));
    REQUIRE(NEAR(shares[6], shares[0]) && NEAR(shares[0] + shares[1], 1));
    ANSWERS(41, elisa_agent_rung_risks(other, ALL(logs), ALL(logs), WIDTH, ALL(classes), ALL(sizes), ALL(risks)));
    const double orders[4 * WIDTH] = {1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1};
    ANSWERS(0, elisa_agent_rung_risks(other, ALL(logs), ALL(orders), WIDTH, ALL(classes), ALL(sizes), ALL(risks)));
    REQUIRE(NEAR(risks[0], shares[1]) && NEAR(risks[1], shares[0]) && NEAR(risks[2], shares[1]) && risks[3] == risks[0]);
    /* Without weights the chances of all classes decide. */
    double all[4 * WIDTH], decided[4];
    ANSWERS(0, elisa_agent_rung_shares(other, ALL(logs), WIDTH, NULL, 0, NULL, 0, 0, ALL(all)));
    ANSWERS(0, elisa_agent_rung_risks(other, ALL(logs), ALL(all), WIDTH, ALL(classes), ALL(sizes), ALL(decided)));
    ANSWERS(0, elisa_agent_rung_risks(other, ALL(logs), NULL, 0, WIDTH, ALL(classes), ALL(sizes), ALL(risks)));
    REQUIRE(memcmp(risks, decided, sizeof risks) == 0);
    /* What a small step of one log weight changes is what is carried back. */
    ANSWERS(0, elisa_agent_rung_shares_back(ALL(logs), WIDTH, ALL(classes), ALL(sizes), 2, ALL(wanted), 0, ALL(back)));
    moved = shares[0];
    logs[2] += 1e-6;
    ANSWERS(0, elisa_agent_rung_shares(other, ALL(logs), WIDTH, ALL(classes), ALL(sizes), 0, ALL(shares)));
    REQUIRE(fabs((shares[0] - moved) / 1e-6 - back[2]) < 1e-5 && back[WIDTH] == 0);
    ANSWERS(0, elisa_agent_rung_risks_back(ALL(logs), ALL(orders), WIDTH, ALL(classes), ALL(sizes), 2, wanted, 4, ALL(back)));
    REQUIRE(back[2] < 0 && back[1] > 0);
    /* A claim, in the order of the classes, and a rung that believes one. */
    static const char claim[] = "{\"temperatures\":[[null,1.5],[[[0,2],1],2.0]]}", other_order[] = "{\"temperatures\":[[[[0,2],1],2.0],[null,1.5]]}";
    uint8_t text[sizeof claim];
    int64_t size;
    ANSWERS(0, elisa_agent_rung_state(plain, ALL(classes), ALL(sizes), 2));
    ANSWERS(0, elisa_agent_rung_state(plain, NULL, 0, NULL, 0, 1.5));
    ANSWERS(162, elisa_agent_rung_claim(plain, &size, 1, text, 3));
    ANSWERS(0, elisa_agent_rung_claim(plain, &size, 1, ALL(text)));
    REQUIRE(size == sizeof claim - 1 && memcmp(text, claim, size) == 0);
    elisa_agent_rung_close(plain);
    ANSWERS(SHAPE, elisa_agent_rung_claimed(text, 3, &plain, 1));
    ANSWERS(0, elisa_agent_rung_claimed((const uint8_t *)other_order, sizeof other_order - 1, &plain, 1));
    ANSWERS(0, elisa_agent_rung_temperature(plain, ALL(classes), ALL(sizes), &found, 1));
    REQUIRE(found == 2);
    elisa_agent_rung_close(plain);
    elisa_agent_rung_close(fitted);
    elisa_agent_rung_close(other);
}

int main(void) {
    in_one_call();
    parsed();
    step_by_step();
    under_automata();
    chosen_by_evidence();
    read_as_terms();
    calibrated();
    return 0;
}
