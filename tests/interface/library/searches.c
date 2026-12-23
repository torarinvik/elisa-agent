/* Searches through elisa_agent_searches.h alone, over experts and witnesses that this program runs: numbers, the
 * successor of one and the product of two. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { MALFORMED = 200, NESTED = 201, STOPPED = 202, REFUSED = 203, SMALL = 87, SHAPE = 20 };
enum { CHARGE, EVALUATE, HINTS, HINT, SUGGEST, NEXT, ANSWER, LEAVE, FALLBACK, NAMES };
enum { SUCCESSOR, PRODUCT, EXPERTS };
enum { ENDED, SUGGESTS, GOES_ON, ASKS };

static const char contracts[] = "n -> n\nn n -> n", witnesses[] = {1, 2}, universe[] = "n";

typedef struct {
    int64_t outputs[64];
    int64_t input, stop_at, calls, labels, left, left_early, turn[16], borrows;
} Host;

static int64_t value(const Host *host, const int64_t **route) {
    const int64_t word = *(*route)++;
    if (word < 0) return host->input;
    if (word == EXPERTS) return 6;
    const int64_t first = value(host, route);
    return word == SUCCESSOR ? first + 1 : first * value(host, route);
}

/* The successor's witness suggests one less, and the product's the first factor from 2 on, after a question. */
static int64_t stepped(Host *host, int64_t expert, int64_t output, int64_t first, int64_t answered, int64_t *turn, int64_t *reply) {
    if (expert == SUCCESSOR) {
        if ((*turn)++) return ENDED;
        host->outputs[first] = output - 1;
        reply[0] = 1, reply[1] = output - 1, reply[2] = 0;
        return SUGGESTS;
    }
    if ((*turn)++ == 0) return ASKS;
    if (answered == 2 || *turn > 2) return ENDED;
    for (int64_t factor = 2; factor < output; factor++)
        if (output % factor == 0) {
            const int64_t parts[] = {factor, output / factor};
            for (int part = 0; part < 2; part++) {
                host->outputs[first + part] = parts[part];
                reply[3 * part] = 1, reply[3 * part + 1] = parts[part], reply[3 * part + 2] = 0;
            }
            return SUGGESTS;
        }
    return ENDED;
}

static int64_t ask(void *context, int64_t question, const int64_t *words, size_t count, const uint8_t *names, size_t size, int64_t *reply,
                   size_t room) {
    static int64_t experts[16], outputs[16];
    Host *host = context;
    if (++host->calls == host->stop_at) return -1;
    REQUIRE(room >= 8);
    switch (question) {
    case EVALUATE: {
        const int64_t *route = words + 2;
        const int64_t found = value(host, &route);
        REQUIRE(words[1] == 0 && route == words + count);
        return found == host->outputs[words[0]];
    }
    case SUGGEST:
        REQUIRE(count == 5 && words[3] == 0);
        experts[words[0]] = words[4];
        outputs[words[0]] = host->outputs[words[2]];
        host->turn[words[0]] = 0;
        return stepped(host, words[4], outputs[words[0]], words[1], 0, &host->turn[words[0]], reply);
    case NEXT: return stepped(host, experts[words[0]], outputs[words[0]], words[1], words[2], &host->turn[words[0]], reply);
    case ANSWER: host->labels++; return words[1] == 0;
    case LEAVE: host->left_early++; return 0;
    case FALLBACK:
        host->borrows++;
        if (host->outputs[words[0]] != 6) return 0;
        reply[0] = 1, reply[1] = 0;
        return 1;
    case CHARGE: return host->left-- > 0;
    case NAMES: REQUIRE(words[0] == 0 && size == 2 && !memcmp(names, "n ", 2)); return 0;
    default: return -1;
    }
}

#define TEXT(text) (const uint8_t *)(text), sizeof(text) - 1

int main(void) {
    uintptr_t proposals = 0, questions = 0, batch = 0;
    int64_t route[16], counts[3];
    ANSWERS(MALFORMED, elisa_agent_proposals_open(TEXT("n ->"), (const uint8_t *)witnesses, 1, TEXT(universe), &proposals, 1));
    ANSWERS(MALFORMED, elisa_agent_proposals_open(TEXT(contracts), (const uint8_t *)witnesses, 1, TEXT(universe), &proposals, 1));
    ANSWERS(0, elisa_agent_proposals_open(TEXT(contracts), (const uint8_t *)witnesses, 2, TEXT(universe), &proposals, 1));

    ElisaAgentProposalRule rule = {.examples = 1, .key = 100, .depth = 8, .expansions = 1000, .nested = 50, .questions = 1};
#define SEARCH(host, room) \
    elisa_agent_proposals_search(proposals, TEXT("n -> n"), NULL, 0, &rule, (uintptr_t)ask, (uintptr_t)(host), route, room, counts, 3)
    /* 7 is two more than 5. The product's witness is asked first, and has nothing to suggest for a prime. */
    Host two = {.outputs = {7}, .input = 5};
    ANSWERS(0, SEARCH(&two, 16));
    REQUIRE(counts[0] == 3 && route[0] == SUCCESSOR && route[1] == SUCCESSOR && route[2] == -1);
    REQUIRE(two.labels == 1 && two.left_early == 1 && counts[2] > 0 && counts[1] > counts[2]);
    ANSWERS(SMALL, SEARCH(&two, 1));
    ANSWERS(0, elisa_agent_proposals_route(proposals, route, 16));
    REQUIRE(route[2] == -1);

    /* 7 from 3 within depth 2: one less is the caller's own route. */
    Host seven = {.outputs = {7}, .input = 3};
    rule.depth = 2;
    ANSWERS(0, SEARCH(&seven, 16));
    REQUIRE(counts[0] == 2 && route[0] == SUCCESSOR && route[1] == EXPERTS && seven.borrows == 1);

    /* 35 = 5 * 7, which only a witness that may ask suggests. */
    Host product = {.outputs = {35}, .input = 5};
    rule.depth = 3;
    ANSWERS(0, SEARCH(&product, 16));
    REQUIRE(counts[0] == 5 && route[0] == PRODUCT && route[1] == -1 && route[2] == SUCCESSOR && route[4] == -1);
    rule.questions = 0;
    ANSWERS(0, SEARCH(&product, 16));
    REQUIRE(counts[0] == 0);

    /* What ends or bounds a search. */
    Host stopped = {.outputs = {90}, .input = 5, .stop_at = 9}, charged = {.outputs = {90}, .input = 5, .left = 7};
    ANSWERS(STOPPED, SEARCH(&stopped, 16));
    rule.charged = 1;
    ANSWERS(0, SEARCH(&charged, 16));
    REQUIRE(counts[0] == 0 && counts[1] + counts[2] == 7);
    rule.charged = 0, rule.expansions = 6;
    ANSWERS(0, SEARCH(&charged, 16));
    REQUIRE(counts[0] == 0 && counts[1] == 6);
    rule.expansions = 100000, rule.nested = 5, rule.depth = 60;
    ANSWERS(NESTED, SEARCH(&charged, 16));
    rule.nested = 0;
    ANSWERS(MALFORMED, SEARCH(&charged, 16));
    elisa_agent_proposals_close(proposals);

    /* Labels: equal questions cost one, and a batch fits as a whole or not at all. */
    const int64_t first[] = {4, 4, 9}, second[] = {9, 5}, third[] = {-1, -1};
    int64_t place, answers[3];
    ANSWERS(0, elisa_agent_questions_open(3, &questions, 1));
    ANSWERS(0, elisa_agent_questions_begin(questions, first, 3, &batch, 1));
    ANSWERS(0, elisa_agent_questions_next(questions, batch, &place, 1));
    REQUIRE(place == 0 && elisa_agent_questions_labels(questions) == 1);
    ANSWERS(0, elisa_agent_questions_keep(questions, batch, 70));
    ANSWERS(SHAPE, elisa_agent_questions_keep(questions, batch, 70));
    ANSWERS(0, elisa_agent_questions_next(questions, batch, &place, 1));
    REQUIRE(place == 2);
    ANSWERS(0, elisa_agent_questions_keep(questions, batch, 71));
    ANSWERS(0, elisa_agent_questions_next(questions, batch, &place, 1));
    REQUIRE(place == -1);
    ANSWERS(0, elisa_agent_questions_end(questions, batch, answers, 3));
    REQUIRE(answers[0] == 70 && answers[1] == 70 && answers[2] == 71);
    ANSWERS(REFUSED, elisa_agent_questions_begin(questions, third, 2, &batch, 1));
    ANSWERS(0, elisa_agent_questions_begin(questions, second, 2, &batch, 1));
    ANSWERS(0, elisa_agent_questions_end(questions, batch, answers, 2));
    REQUIRE(answers[0] == -1 && answers[1] == -1 && elisa_agent_questions_labels(questions) == 2);
    elisa_agent_questions_close(questions);
    return 0;
}
