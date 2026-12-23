/* Asks experts in the order a chooser gives, some of them out of turn, and practises what a practice gives. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"
#include "elisa_agent_choosing.h"
#include "require.h"

enum { SHAPE = 20 };
#define ALL(array) (array), sizeof(array) / sizeof *(array)

static int64_t following(uintptr_t chooser, double *chance) {
    int64_t expert;
    ANSWERS(0, elisa_agent_chooser_next(chooser, &expert, 1, chance, 1));
    return expert;
}

static int64_t judged(uintptr_t chooser, double paid, uint32_t out) {
    int64_t expert;
    ANSWERS(0, elisa_agent_chooser_judge(chooser, paid, out, &expert, 1));
    return expert;
}

/* Two experts and a router, which leads to the first of them in another situation. */
static void routed(void) {
    const double terms[7] = {14, 50, 0, 0, 0, 1, 1}, sharpless[7] = {0, 50, 0, 0, 0, 1, 1};
    const double east[2] = {1, 0}, north[2] = {0, 3}, flat[1] = {1}, costs[3] = {1, 1, 1}, seen[2] = {1, 0.9};
    const int64_t experts[3] = {4, 7, 9};
    double chance, first, belief;
    uintptr_t chooser;
    ANSWERS(SHAPE, elisa_agent_chooser_open(ALL(sharpless), &chooser, 1));
    ANSWERS(0, elisa_agent_chooser_open(ALL(terms), &chooser, 1));
    ANSWERS(0, elisa_agent_chooser_key(chooser, 7, ALL(east)));
    ANSWERS(0, elisa_agent_chooser_key(chooser, 9, ALL(north)));
    ANSWERS(SHAPE, elisa_agent_chooser_key(chooser, 9, ALL(flat)));
    for (int turn = 0; turn < 2; turn++) {
        ANSWERS(0, elisa_agent_chooser_begin(chooser));
        ANSWERS(SHAPE, elisa_agent_chooser_offer(chooser, 0, ALL(experts), costs, 2, ALL(seen), 3));
        ANSWERS(0, elisa_agent_chooser_offer(chooser, 0, ALL(experts), ALL(costs), ALL(seen), 3));
        REQUIRE(following(chooser, &first) == 7);
        ANSWERS(0, elisa_agent_chooser_offer(chooser, 1, experts, 2, costs, 2, NULL, 0, 3));
        REQUIRE(following(chooser, &chance) == 9 || chance == first / 2);
        while (following(chooser, &chance) >= 0) REQUIRE(chance <= first);
        REQUIRE(chance == 0);
        ANSWERS(0, elisa_agent_chooser_begin(chooser));
        ANSWERS(0, elisa_agent_chooser_offer(chooser, 0, ALL(experts), ALL(costs), ALL(seen), 1));
        REQUIRE(following(chooser, &chance) == 7);
        ANSWERS(0, elisa_agent_chooser_answered(chooser, &belief, 1));
        REQUIRE(belief == (turn ? 0.5 : 1.0));
        REQUIRE(following(chooser, &chance) == -1);
        REQUIRE(judged(chooser, 0, 0) == -1 && judged(chooser, 0, 1) == 7);
    }
    elisa_agent_chooser_close(chooser);
}

/* An expert that the order puts last is found, for no more than the allowance. */
static void explored(void) {
    const double terms[7] = {14, 20, 0.2, 1, 0, 1, 1}, costs[4] = {1, 1, 1, 1};
    const int64_t experts[4] = {0, 1, 2, 3};
    uintptr_t chooser;
    double chance, belief;
    int found = 0, asked = 0;
    ANSWERS(0, elisa_agent_chooser_open(ALL(terms), &chooser, 1));
    for (int step = 0; step < 200; step++) {
        ANSWERS(0, elisa_agent_chooser_begin(chooser));
        ANSWERS(0, elisa_agent_chooser_offer(chooser, 0, ALL(experts), ALL(costs), NULL, 0, 4));
        int64_t expert = following(chooser, &chance);
        asked++;
        found += expert == 3;
        ANSWERS(0, elisa_agent_chooser_answered(chooser, &belief, 1));
        REQUIRE(judged(chooser, expert == 3, 1) == expert);
    }
    REQUIRE(asked == 200 && found > 5 && found < 200);
    elisa_agent_chooser_close(chooser);
}

/* What moves is practised most, and nothing is set aside for good. */
static void practised(void) {
    const int64_t things[3] = {0, 1, 2};
    const double costs[3] = {1, 1, 1}, unpaid[3] = {1, 0, 1};
    uintptr_t practice;
    int64_t thing, last[3] = {0, 0, 0}, turns[3] = {0, 0, 0};
    ANSWERS(SHAPE, elisa_agent_practice_open(0, 5, &practice, 1));
    ANSWERS(0, elisa_agent_practice_open(4, 5, &practice, 1));
    ANSWERS(SHAPE, elisa_agent_practice_next(practice, ALL(things), ALL(unpaid), &thing, 1));
    for (int64_t turn = 1; turn <= 600; turn++) {
        ANSWERS(0, elisa_agent_practice_next(practice, ALL(things), ALL(costs), &thing, 1));
        REQUIRE(turn - last[thing] <= 16 || turn < 30);
        last[thing] = turn;
        turns[thing]++;
        ANSWERS(0, elisa_agent_practice_note(practice, thing, thing == 1 ? (double)turns[1] / 600 : 0.5));
    }
    REQUIRE(turns[1] > 300);
    elisa_agent_practice_close(practice);
}

/* However long a chooser lives, its steps leave nothing behind. */
static void lasting(void) {
    const double terms[7] = {14, 20, 0.2, 1, 0, 1, 1}, costs[4] = {1, 1, 1, 1};
    const int64_t experts[4] = {0, 1, 2, 3};
    uintptr_t chooser;
    double chance, belief;
    int64_t held = 0;
    ANSWERS(0, elisa_agent_chooser_open(ALL(terms), &chooser, 1));
    for (int step = 0; step < 20000; step++) {
        ANSWERS(0, elisa_agent_chooser_begin(chooser));
        ANSWERS(0, elisa_agent_chooser_offer(chooser, 0, ALL(experts), ALL(costs), NULL, 0, 4));
        int64_t expert = following(chooser, &chance);
        ANSWERS(0, elisa_agent_chooser_answered(chooser, &belief, 1));
        REQUIRE(judged(chooser, expert == 3, 1) == expert);
        if (step == 1000)
            held = most_held();
    }
    /* A hundred bytes left behind by each step would come to twice this. */
    REQUIRE(most_held() - held < 800000);
    elisa_agent_chooser_close(chooser);
}

/* The first signal doubts the second action, the other nothing. */
static int64_t doubt(uintptr_t context, int64_t action, int64_t signal, double *told) {
    int64_t *asked = (int64_t *)context;
    if (++*asked > 100) return -1;
    *told = signal == 0 && action == 1 ? 1 : 0;
    return 0;
}

static void allowed(void) {
    const double terms[6] = {0.25, 1, 0.05, 0.5, 0.25, 1}, offers[15] = {1, 0, 0, 0, 0, 0.5, 0, 0, 0, 0, 9, 0, 0, 0.9, 0};
    double worths[2], shares[2], left[2], trust[2];
    uintptr_t allowance;
    int64_t asked = 0, place;
    ANSWERS(SHAPE, elisa_agent_allowance_open(terms, 5, 2, &allowance, 1));
    ANSWERS(0, elisa_agent_allowance_open(ALL(terms), 2, &allowance, 1));
#define PROPOSE(LIMIT) elisa_agent_allowance_propose(allowance, ALL(offers), 1, LIMIT, (uintptr_t)doubt, (uintptr_t)&asked, &place, 1, ALL(worths), ALL(shares))
    ANSWERS(0, PROPOSE(0.5));
    REQUIRE(asked == 4 && place == 1 && worths[0] == 0.5 && worths[1] == 0.5 && shares[0] == 1 && shares[1] == 0);
    ANSWERS(0, elisa_agent_allowance_commit(allowance, worths[1]));
    ANSWERS(200, elisa_agent_allowance_commit(allowance, worths[1]));
    ANSWERS(0, elisa_agent_allowance_pay(allowance, worths[1], worths[0], ALL(shares), 1.5));
    ANSWERS(0, elisa_agent_allowance_state(allowance, ALL(left), ALL(trust)));
    REQUIRE(left[0] == 0 && left[1] == 0.5 && trust[0] == 1 && trust[1] == 1);
    /* What is left does not cover the second any more. */
    ANSWERS(0, PROPOSE(0.5));
    REQUIRE(place == 0 && worths[1] == 0);
    ANSWERS(0, PROPOSE(-1));
    REQUIRE(place == -1);
    asked = 100;
    ANSWERS(202, PROPOSE(0.5));
    elisa_agent_allowance_close(allowance);
}

int main(void) {
    allowed();
    lasting();
    routed();
    explored();
    practised();
    puts("choosing: ok");
    return 0;
}
