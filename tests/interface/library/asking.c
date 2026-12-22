/* Learns what an asking is worth, how sure to be and whom to believe through elisa_agent.h alone. */
#include <math.h>

#include "elisa_agent.h"
#include "require.h"

enum { SHAPE = 20, OUTSIDE = 45, WORDS = 46, BANDS = 10, PLACES = 3, OPTIONS = 2, WAYS = 2 };

static double chance(uint64_t *state) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (double)(*state >> 11) / 9007199254740992.0;
}

/* Two askings from one band lead to chances in the bands around 0.95 and 0.75, and a further one leads on. */
static void valued(void) {
    const int64_t options[OPTIONS] = {0, 1}, ways[2 * WAYS] = {0, 1, 1, 2}, open[1] = {0}, later[1] = {1};
    const double before[2] = {0.62, 0.68}, after[2] = {0.93, 0.72}, further = 0.72, last = 0.99, prices[OPTIONS] = {0, 0};
    double charges[OPTIONS] = {0.1, 0.1}, middles[BANDS], counts[WAYS * BANDS * BANDS] = {0}, answers[PLACES * BANDS * 2] = {0};
    double cells[(PLACES + 3 * OPTIONS) * BANDS], worths[2];
    int64_t choice;
    size_t size = elisa_agent_asking_cells(BANDS, PLACES, OPTIONS);
    REQUIRE(size == sizeof cells / sizeof *cells);
    for (int band = 0; band < BANDS; band++) middles[band] = (band + 0.5) / BANDS;
    ANSWERS(0, elisa_agent_asking_note(counts, BANDS * BANDS, BANDS, before, 2, after, 2));
    ANSWERS(OUTSIDE, elisa_agent_asking_note(counts, BANDS * BANDS, BANDS, &charges[0], 1, (const double[]){1.5}, 1));
    ANSWERS(0, elisa_agent_asking_value(BANDS, PLACES, options, OPTIONS, ways, 2 * WAYS, counts, WAYS * BANDS * BANDS, answers,
                                        PLACES * BANDS * 2, charges, OPTIONS, prices, OPTIONS, middles, BANDS, 8, 1000, cells, size));
    ANSWERS(0, elisa_agent_asking_offer(BANDS, PLACES, OPTIONS, 8, cells, size, answers, PLACES * BANDS * 2, 0, 0.65, 0.65,
                                        open, 1, -1, &choice, 1, worths, 2));
    REQUIRE(choice == 0 && fabs(worths[0] - 0.9 * 0.85) < 1e-12 && worths[1] == 0.65);
    ANSWERS(0, elisa_agent_asking_offer(BANDS, PLACES, OPTIONS, 8, cells, size, answers, PLACES * BANDS * 2, 1, 0.65, 0.65,
                                        later, 1, -1, &choice, 1, worths, 2));
    REQUIRE(choice == -1);
    ANSWERS(0, elisa_agent_asking_note(counts + BANDS * BANDS, BANDS * BANDS, BANDS, &further, 1, &last, 1));
    ANSWERS(0, elisa_agent_asking_judge(answers, 2 * BANDS, BANDS, 0.65, 0.0));
    ANSWERS(0, elisa_agent_asking_value(BANDS, PLACES, options, OPTIONS, ways, 2 * WAYS, counts, WAYS * BANDS * BANDS, answers,
                                        PLACES * BANDS * 2, charges, OPTIONS, prices, OPTIONS, middles, BANDS, 8, 1000, cells, size));
    ANSWERS(0, elisa_agent_asking_offer(BANDS, PLACES, OPTIONS, 8, cells, size, answers, PLACES * BANDS * 2, 0, 0.65, 0.65,
                                        open, 1, -1, &choice, 1, worths, 2));
    REQUIRE(choice == 0 && fabs(worths[0] - 0.9 * (0.95 + 0.9 * 0.95) / 2) < 1e-12 && fabs(worths[1] - 8 * 0.65 / 9) < 1e-12);
    ANSWERS(SHAPE, elisa_agent_asking_offer(BANDS, PLACES, OPTIONS, 8, cells, size - 1, answers, PLACES * BANDS * 2, 0, 0.65, 0.65,
                                            open, 1, -1, &choice, 1, worths, 2));
}

/* A true 0.75 that becomes 0.95 or 0.35, stated as odds to the power 1 / 0.625. */
static void sure(void) {
    const double before[6] = {0.853, 0.853, 0.853, 0.853, 0.853, 0.853};
    const double after[6] = {0.991, 0.991, 0.271, 0.991, 0.991, 0.271};
    double power, read;
    ANSWERS(0, elisa_agent_sureness_power(before, 6, after, 6, 0.0, &power, 1));
    REQUIRE(fabs(power - 1.6) < 0.05);
    ANSWERS(0, elisa_agent_sureness_read(before, 1, power, &read, 1));
    REQUIRE(fabs(read - 0.75) < 0.01);
    ANSWERS(0, elisa_agent_sureness_power(before, 6, after, 6, 1e9, &power, 1));
    REQUIRE(power == 1);
    ANSWERS(SHAPE, elisa_agent_sureness_power(before, 6, after, 5, 1, &power, 1));
}

/* One source names what is right nine times in ten, the other says anything. */
static void believed(void) {
    enum { NAMES = 400, ANSWERS_THERE = 2 };
    static _Thread_local int64_t columns[2 * NAMES], ends[NAMES], named[NAMES];
    static _Thread_local double words[2 * NAMES * ANSWERS_THERE];
    uint64_t state = 7, steps;
    double weights[2] = {0, 0}, chances[ANSWERS_THERE];
    for (int name = 0; name < NAMES; name++) {
        named[name] = chance(&state) < 0.5;
        int64_t said[2] = {chance(&state) < 0.9 ? named[name] : 1 - named[name], chance(&state) < 0.5};
        for (int source = 0; source < 2; source++) {
            columns[2 * name + source] = source;
            for (int answer = 0; answer < ANSWERS_THERE; answer++)
                words[(2 * name + source) * ANSWERS_THERE + answer] = said[source] == answer;
        }
        ends[name] = 2 * name + 2;
    }
    ANSWERS(0, elisa_agent_sources_fit(columns, 2 * NAMES, words, 2 * NAMES * ANSWERS_THERE, ends, NAMES, named, NAMES,
                                       ANSWERS_THERE, 0, 1, 25, 1e-6, weights, 2, &steps, 1));
    REQUIRE(steps > 1 && steps < 25);
    REQUIRE(fabs(weights[0] - elisa_agent_sources_weight(0.9, ANSWERS_THERE)) < 0.5 && fabs(weights[1]) < 0.5);
    weights[0] = elisa_agent_sources_weight(0.9, ANSWERS_THERE);
    ANSWERS(0, elisa_agent_sources_chances(weights, 1, (const double[]){1, 0}, 2, chances, ANSWERS_THERE));
    REQUIRE(fabs(chances[0] - 0.9) < 1e-12 && fabs(chances[0] + chances[1] - 1) < 1e-12);
    weights[0] = INFINITY;
    ANSWERS(WORDS, elisa_agent_sources_chances(weights, 1, (const double[]){1, 0}, 2, chances, ANSWERS_THERE));
}

void asked(void) {
    valued();
    sure();
    believed();
}
