/* Judges evidence through elisa_agent.h alone: signatures, calibrated decisions, the charges of routes and climbs. */
#include <math.h>
#include <string.h>

#include "elisa_agent.h"
#include "require.h"

enum { SHAPE = 20, RANGE = 40, UNFITTED = 41, GRAPH = 42, CHARGE = 43, ENDED = 44 };

static void bytes_of(const char *digits, uint8_t *bytes, size_t count) {
    for (size_t index = 0; index < count; index++) {
        unsigned value;
        REQUIRE(sscanf(digits + 2 * index, "%2x", &value) == 1);
        bytes[index] = (uint8_t)value;
    }
}

/* The third test of RFC 8032, section 7.1. */
static void trusted(void) {
    uint8_t keys[64] = {0}, signature[64], message[2] = {0xaf, 0x82}, *key = keys + 32;
    bytes_of("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025", key, 32);
    bytes_of("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
             "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a", signature, 64);
    REQUIRE(elisa_agent_trust_accepts(keys, 64, key, 32, message, 2, signature, 64) == 1);
    REQUIRE(elisa_agent_trust_accepts(keys, 32, key, 32, message, 2, signature, 64) == 0);
    REQUIRE(elisa_agent_trust_accepts(keys, 64, key, 32, message, 1, signature, 64) == 0);
    REQUIRE(elisa_agent_trust_accepts(keys, 64, key, 32, message, 2, signature, 63) == 0);
    signature[63] ^= 1;
    REQUIRE(elisa_agent_trust_accepts(keys, 64, key, 32, message, 2, signature, 64) == 0);
}

/* The same test signed, and a new key that opens again from its seed. */
static void signing(void) {
    uint8_t seed[32], key[32], expected[64], signature[64], again[64], message[2] = {0xaf, 0x82};
    uintptr_t signer, same;
    bytes_of("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7", seed, 32);
    bytes_of("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
             "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a", expected, 64);
    ANSWERS(SHAPE, elisa_agent_signer_open(seed, 31, &signer, 1));
    ANSWERS(0, elisa_agent_signer_open(seed, 32, &signer, 1));
    ANSWERS(0, elisa_agent_signer_key(signer, key, 32));
    ANSWERS(SHAPE, elisa_agent_signer_sign(signer, message, 2, signature, 63));
    ANSWERS(0, elisa_agent_signer_sign(signer, message, 2, signature, 64));
    REQUIRE(memcmp(signature, expected, 64) == 0);
    REQUIRE(elisa_agent_trust_accepts(key, 32, key, 32, message, 2, signature, 64) == 1);
    elisa_agent_signer_close(signer);
    ANSWERS(0, elisa_agent_signer_draw(&signer, 1));
    ANSWERS(0, elisa_agent_signer_seed(signer, seed, 32));
    ANSWERS(0, elisa_agent_signer_open(seed, 32, &same, 1));
    ANSWERS(0, elisa_agent_signer_sign(signer, NULL, 0, signature, 64));
    ANSWERS(0, elisa_agent_signer_sign(same, NULL, 0, again, 64));
    REQUIRE(memcmp(signature, again, 64) == 0 && memcmp(signature, expected, 64) != 0);
    elisa_agent_signer_close(signer);
    elisa_agent_signer_close(same);
    ANSWERS(SHAPE, elisa_agent_signer_key(0, key, 32));
    elisa_agent_signer_close(0);
}

static void calibrated(void) {
    /* Eight readings of three classes. The expert says 0.9 and is right three times in four. */
    double weights[24], logs[24], risks[8], shares[16], fitted, again[3];
    int64_t labels[8], members[8], columns[3] = {2, 0, 1}, groups[3] = {0, 1, 1}, all[3] = {0, 1, 2}, other[1] = {2};
    uint64_t matched;
    for (int row = 0; row < 8; row++) {
        double reading[3] = {0.9, 0.05, 0.05};
        memcpy(weights + 3 * row, reading, sizeof reading);
        labels[row] = row % 4 == 3;
        members[row] = row % 2 ? 2 : 0;
    }
    ANSWERS(0, elisa_agent_calibration_logs(weights, 24, logs, 24));
    REQUIRE(logs[0] == log(0.9));
    ANSWERS(SHAPE, elisa_agent_calibration_logs(weights, 24, logs, 23));
    ANSWERS(0, elisa_agent_calibration_temperature(logs, 24, 3, labels, 8, NULL, 0, NULL, 0, 0, &matched, 1, &fitted, 1));
    REQUIRE(matched == 8 && fitted > 1.5 && fitted < 2.0);
    ANSWERS(0, elisa_agent_calibration_risks(logs, 24, weights, 24, NULL, 0, 3, fitted, risks, 8));
    REQUIRE(fabs(risks[0] - 0.25) < 0.03 && risks[7] == risks[0]);
    ANSWERS(0, elisa_agent_calibration_risks(logs, 24, weights, 24, groups, 3, 2, 1.0, risks, 8));
    REQUIRE(fabs(risks[0] - 0.1) < 1e-12);
    ANSWERS(0, elisa_agent_calibration_shares(logs, 24, groups, 3, 2, 1.0, 0, shares, 16));
    REQUIRE(fabs(shares[0] - 0.9) < 1e-12 && fabs(shares[1] - 0.1) < 1e-12);
    ANSWERS(RANGE, elisa_agent_calibration_shares(logs, 24, groups, 3, 1, 1.0, 0, shares, 8));
    ANSWERS(0, elisa_agent_calibration_temperature(logs, 24, 3, labels, 8, columns, 3, groups, 3, 2, &matched, 1, &fitted, 1));
    REQUIRE(matched == 8 && fitted > 0.0);
    ANSWERS(0, elisa_agent_calibration_temperature(logs, 24, 3, labels, 8, other, 1, all, 1, 1, &matched, 1, &fitted, 1));
    REQUIRE(matched == 0 && fitted == 1.0);
    ANSWERS(0, elisa_agent_calibration_grouped(logs, 24, 3, labels, 8, members, 8, again, 3));
    REQUIRE(again[0] == 0.1 && again[1] == 0.0 && again[2] > 3.9 && again[2] < 4.5);
    logs[0] = NAN;
    ANSWERS(UNFITTED, elisa_agent_calibration_temperature(logs, 24, 3, labels, 8, NULL, 0, NULL, 0, 0, &matched, 1, &fitted, 1));
}

static void charged(void) {
    /* A leaf, an expert on it, and one that calls that route in a slot 1 + 2 × length times. */
    const int64_t sources[3] = {-1, -3, -4}, splits[3] = {0, 0, 2}, ends[3] = {0, 1, 3}, inputs[3] = {0, 1, 0};
    const double fixed[3] = {0, 1, 0}, rates[3] = {0, 2, 0}, bounds[2] = {0.01, 0.125}, missing[2] = {-1, 0.125};
    const int64_t roots[2] = {1, 2}, lengths[2] = {0, 3}, cyclic[3] = {1, 1, 0};
    double charges[4], counts[2];
    ANSWERS(0, elisa_agent_charges_evaluate(2, sources, 3, splits, 3, ends, 3, inputs, 3, fixed, 3, rates, 3, roots, 2,
                                            lengths, 2, bounds, 2, charges, 4));
    REQUIRE(charges[0] == 0.01 && charges[1] == 0.125 + 0.01 && charges[2] == 0.01 && charges[3] == 0.125 + 7 * 0.01);
    ANSWERS(0, elisa_agent_charges_evaluate(2, sources, 3, splits, 3, ends, 3, inputs, 3, fixed, 3, rates, 3, roots, 2,
                                            lengths, 1, missing, 2, charges, 2));
    REQUIRE(charges[0] == -1 && charges[1] == -1);
    ANSWERS(GRAPH, elisa_agent_charges_evaluate(2, sources, 3, splits, 3, ends, 3, cyclic, 3, fixed, 3, rates, 3, roots, 2,
                                                lengths, 2, bounds, 2, charges, 4));
    ANSWERS(0, elisa_agent_charges_counts(2, sources, 3, splits, 3, ends, 3, inputs, 3, fixed, 3, rates, 3, 2, 3, counts, 2));
    REQUIRE(counts[0] == 7 && counts[1] == 1);
    ANSWERS(0, elisa_agent_charges_levels(0.05, counts, 2));
    REQUIRE(counts[0] > 0.04 && counts[0] + counts[1] <= 0.05);
    ANSWERS(CHARGE, elisa_agent_charges_levels(1.5, counts, 2));
}

/* Two items, the second with a costlier reading left that settles it. The climb outlives each call. */
static void climbed(void) {
    enum { ITEMS = 2, RUNGS = 5 };
    const int64_t heights[ITEMS] = {2, 3};
    const double costs[RUNGS] = {1, 10, 1, 2, 4}, begun[ITEMS] = {0.1, 0.2};
    uint64_t places[16];
    double numbers[16], measures[2], charge;
    int64_t step[3];
    size_t place_count = elisa_agent_ladder_places(ITEMS), number_count = elisa_agent_ladder_numbers(ITEMS, RUNGS);
    REQUIRE(place_count <= 16 && number_count <= 16);
    ANSWERS(SHAPE, elisa_agent_ladder_begin(places, place_count, numbers, number_count, heights, ITEMS, costs, 4, 0, 0.125, 0, 0));
    ANSWERS(0, elisa_agent_ladder_begin(places, place_count, numbers, number_count, heights, ITEMS, costs, RUNGS, 0, 0.125, 0, 0));
    ANSWERS(SHAPE, elisa_agent_ladder_advance(places, place_count, numbers, number_count, begun, 1, step, 3, measures, 2));
    ANSWERS(0, elisa_agent_ladder_advance(places, place_count, numbers, number_count, begun, ITEMS, step, 3, measures, 2));
    REQUIRE(step[0] == 0 && step[1] == 1 && step[2] == 1 && measures[0] >= 0.3 && measures[1] == 2);
    charge = -1;
    ANSWERS(0, elisa_agent_ladder_advance(places, place_count, numbers, number_count, &charge, 1, step, 3, measures, 2));
    REQUIRE(step[0] == 0 && step[1] == 1 && step[2] == 2 && isinf(measures[0]) && measures[1] == 4);
    charge = 0;
    ANSWERS(0, elisa_agent_ladder_advance(places, place_count, numbers, number_count, &charge, 1, step, 3, measures, 2));
    REQUIRE(step[0] == 1 && measures[0] == 0.1 && measures[1] == 8);
    ANSWERS(ENDED, elisa_agent_ladder_advance(places, place_count, numbers, number_count, &charge, 1, step, 3, measures, 2));
    ANSWERS(0, elisa_agent_ladder_begin(places, place_count, numbers, number_count, heights, ITEMS, costs, RUNGS, 9, 0.125, 1, 1));
    ANSWERS(0, elisa_agent_ladder_advance(places, place_count, numbers, number_count, begun, ITEMS, step, 3, measures, 2));
    REQUIRE(step[0] == 2 && measures[1] == 18);
}

/* A climb that asks for a floor, whether to stop and which item is worth most, over an account of its own. */
static void climbed_by_asking(void) {
    enum { ITEMS = 3, RUNGS = 6 };
    const int64_t heights[ITEMS] = {2, 1, 3}, twice[2] = {2, 2}, charged[2] = {2, 0};
    const double costs[RUNGS] = {1, 3, 1, 1, 2, 4}, charges[2] = {0.25, 0.5}, less[2] = {0, 0.5}, scores[2] = {1, 7}, unknown[2] = {1, NAN};
    uint64_t places[32], count;
    double numbers[32], measures[3], answer = 0, prices[ITEMS], sums[ITEMS];
    int64_t step[3], items[ITEMS];
    size_t place_count = elisa_agent_ladder_places(ITEMS), number_count = elisa_agent_ladder_numbers(ITEMS, RUNGS);
    REQUIRE(place_count <= 32 && number_count <= 32);
#define CLIMB places, place_count, numbers, number_count
    ANSWERS(SHAPE, elisa_agent_ladder_begin_asking(CLIMB, heights, ITEMS, costs, RUNGS, 0, 0.5, 3, 0));
    ANSWERS(0, elisa_agent_ladder_begin_asking(CLIMB, heights, ITEMS, costs, RUNGS, 0, 0.5, 2, 6));
    ANSWERS(0, elisa_agent_ladder_settled(CLIMB, items, ITEMS, &count, 1));
    REQUIRE(count == 1 && items[0] == 1);
    ANSWERS(SHAPE, elisa_agent_ladder_account(CLIMB, twice, 2, charges, 2, 1, step, 3, measures, 3));
    ANSWERS(0, elisa_agent_ladder_account(CLIMB, charged, 2, charges, 2, 1, step, 3, measures, 3));
    REQUIRE(step[0] == 3 && measures[0] == 0.75 && measures[1] == 3 && measures[2] == 0.75);
    ANSWERS(ENDED, elisa_agent_ladder_account(CLIMB, charged, 2, charges, 2, 1, step, 3, measures, 3));
    ANSWERS(0, elisa_agent_ladder_advance(CLIMB, &answer, 1, step, 3, measures, 3));
    REQUIRE(step[0] == 4);
    ANSWERS(0, elisa_agent_ladder_advance(CLIMB, &answer, 1, step, 3, measures, 3));
    REQUIRE(step[0] == 5);
    ANSWERS(0, elisa_agent_ladder_candidates(CLIMB, items, ITEMS, sums, ITEMS, prices, ITEMS, &count, 1));
    REQUIRE(count == 2 && items[0] == 2 && items[1] == 0 && sums[1] == 0.5 && prices[0] == 2 && prices[1] == 3);
    ANSWERS(246, elisa_agent_ladder_advance(CLIMB, unknown, 2, step, 3, measures, 3));
    ANSWERS(0, elisa_agent_ladder_advance(CLIMB, scores, 2, step, 3, measures, 3));
    REQUIRE(step[0] == 0 && step[1] == 0 && step[2] == 1);
    ANSWERS(0, elisa_agent_ladder_account(CLIMB, charged, 2, less, 2, 0, step, 3, measures, 3));
    REQUIRE(step[0] == 3 && isinf(measures[0]) && measures[1] == 6);
    ANSWERS(0, elisa_agent_ladder_rungs(CLIMB, items, ITEMS, &count, 1));
    REQUIRE(count == 3 && items[0] == 1 && items[1] == 0 && items[2] == 0);
    answer = 0.6;
    ANSWERS(0, elisa_agent_ladder_advance(CLIMB, &answer, 1, step, 3, measures, 3));
    REQUIRE(step[0] == 2);
#undef CLIMB
}

/* What a report says of rates and counts. */
static void reported(void) {
    uint8_t first[100], second[100];
    double interval[2], numbers[3], tails[3], rate;
    int64_t failures;
    for (int k = 0; k < 100; k++) first[k] = k < 90, second[k] = k < 95;
    ANSWERS(0, elisa_agent_rates_interval(50, 100, 1.959963984540054, interval, 2));
    REQUIRE(fabs(interval[0] - 0.4038) < 1e-4 && fabs(interval[1] - 0.5962) < 1e-4);
    ANSWERS(0, elisa_agent_rates_interval(0, 0, 2, interval, 2));
    REQUIRE(interval[0] == 0 && interval[1] == 1);
    ANSWERS(23, elisa_agent_rates_interval(2, 1, 2, interval, 2));
    ANSWERS(0, elisa_agent_rates_difference(first, 100, second, 100, 2, numbers, 3));
    REQUIRE(fabs(numbers[0] - 0.05) < 1e-12 && numbers[1] > 0 && fabs(numbers[1] + numbers[2] - 0.1) < 1e-12);
    ANSWERS(SHAPE, elisa_agent_rates_difference(first, 100, second, 99, 2, numbers, 3));
    ANSWERS(0, elisa_agent_rates_upper(0, 6, 0.05, &rate, 1));
    REQUIRE(fabs(rate - (1 - pow(0.05, 1.0 / 6))) < 1e-9);
    ANSWERS(0, elisa_agent_rates_cutoff(100, 0.05, 0.1, &failures, 1));
    ANSWERS(0, elisa_agent_rates_upper((uint64_t)failures, 100, 0.05, &rate, 1));
    REQUIRE(rate <= 0.1);
    ANSWERS(0, elisa_agent_rates_upper((uint64_t)failures + 1, 100, 0.05, &rate, 1));
    REQUIRE(rate > 0.1);
    const double chances[3] = {0.5, 0.5, 1};
    ANSWERS(0, elisa_agent_counts_tails(2, chances, 3, tails, 3));
    REQUIRE(tails[0] == 0.75 && tails[1] == 0.75 && tails[2] >= 0.75 && tails[2] < 0.75 + 1e-12);
    ANSWERS(0, elisa_agent_counts_tails(4, chances, 3, tails, 3));
    REQUIRE(tails[0] == 0 && tails[1] == 1 && tails[2] == 0);
}

/* What is proved of a limit, and shares of a chance of error. */
static void proved(void) {
    const double low[3] = {0.4, 0.5, 1}, high[3] = {0.5, 0.5, 1};
    double bound, chance, limit, share;
    uint32_t above, within;
    ANSWERS(0, elisa_agent_counts_above(2, low, 3, high, 3, &bound, 1));
    REQUIRE(bound >= 0.75 && bound < 0.8 + 1e-12);
    ANSWERS(0, elisa_agent_counts_above(2, high, 3, high, 3, &bound, 1));
    REQUIRE(bound >= 0.75 && bound < 0.75 + 1e-12);
    ANSWERS(23, elisa_agent_counts_above(2, high, 3, low, 3, &bound, 1));
    ANSWERS(SHAPE, elisa_agent_counts_above(2, low, 3, high, 2, &bound, 1));
    ANSWERS(0, elisa_agent_counts_most(1, 3, 0.5, &chance, 1));
    REQUIRE(fabs(chance - 0.5) < 1e-12);
    ANSWERS(23, elisa_agent_counts_most(1, -1, 0.5, &chance, 1));
    ANSWERS(0, elisa_agent_rates_upper(3, 100, 0.05, &limit, 1));
    for (int side = -1; side <= 1; side += 2) {
        ANSWERS(0, elisa_agent_rates_exceeds(3, 100, 0.05, limit + side * 1e-6, &above, 1));
        ANSWERS(0, elisa_agent_rates_within(3, 100, 0.05, limit + side * 1e-6, &within, 1));
        REQUIRE(above == (side < 0) && within == (side > 0));
    }
    ANSWERS(23, elisa_agent_rates_within(3, 2, 0.05, limit, &within, 1));
    ANSWERS(0, elisa_agent_audits_share(0.05, 3, &share, 1));
    REQUIRE(3 * share <= 0.05 && share > 0.05 / 3 - 1e-15);
    ANSWERS(0, elisa_agent_audits_share(0.5, UINT64_MAX, &share, 1));
    REQUIRE(share > 0 && share <= ldexp(1, -65) * (1 + 1e-12));
    ANSWERS(23, elisa_agent_audits_share(0.05, 0, &share, 1));
}

void judged(void) {
    trusted();
    signing();
    calibrated();
    charged();
    climbed();
    climbed_by_asking();
    reported();
    proved();
}
