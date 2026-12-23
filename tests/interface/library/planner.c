/* Plans over installed experts through elisa_agent_planning.h: planner EXPERTS, a folder that holds
 * doubling.elisa and ../described.elisa built as libraries. */
#include <math.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_planning.h"
#include "require.h"

enum {
    SMALL = 7, SHAPE = 20, FOLDER = 31, MALFORMED = 100, OPEN = 101, EXCEEDED = 102, UNKNOWN = 103, PRICE = 104,
    REQUIRED = 305, RANK = 306, ANOTHER = 307, UNASKED = 308, GIVEN = -1, MAPPED = -2, WORDS = 200
};

/* A whole array as the two arguments a view takes, and a text without its zero. */
#define ALL(array) (array), sizeof(array) / sizeof *(array)
#define TEXT(text) (const uint8_t *)(text), strlen(text)
#define NONE NULL, 0

static uintptr_t planner;
static int64_t nodes[WORDS], found[3];

/* Asks for a route with these inputs used and these experts left out. */
#define ROUTE(expected, request, depth, stable, required, excluded) \
    ANSWERS(expected, elisa_agent_planner_route(planner, TEXT(request), required, excluded, depth, stable, ALL(nodes), ALL(found)))

/* The words of a node of the last plan, its own number and their count left out. */
static const int64_t *node(int64_t number) {
    for (int64_t at = 0; at < found[2]; at += 2 + nodes[at + 1]) {
        REQUIRE(nodes[at + 1] > 0);
        if (nodes[at] == number) return nodes + at + 2;
    }
    REQUIRE(!"no such node");
    return NULL;
}

static int names(int64_t type, const char *expected) {
    uint8_t name[64];
    int64_t length;
    ANSWERS(0, elisa_agent_planner_type(planner, type, ALL(name), &length, 1));
    return (size_t)length == strlen(expected) && memcmp(name, expected, length) == 0;
}

static void add(int32_t expected, const char *contracts, const double *costs, size_t experts, const double *calls,
                size_t numbers, int64_t total) {
    int64_t count = total;
    ANSWERS(expected, elisa_agent_planner_add(planner, TEXT(contracts), costs, experts, calls, numbers, &count, 1));
    REQUIRE(count == total);
}

static void routes(void) {
    const double costs[] = {1, 2, 4, 8, 16};
    /* Experts 0 to 3: three steps, and a way to apply a step to every element. */
    const double calls[] = {0, 1, 0, 0.5};
    add(0, "image -> words\nwords -> seq[word]\nword -> number\n(?a -> ?b) seq[?a] -> list[?b]", costs, 4, ALL(calls), 4);
    ROUTE(0, "image -> words", 8, 1, NONE, NONE);
    REQUIRE(found[0] == 1 && node(found[1])[0] == 0);
    const int64_t *input = node(node(found[1])[1]);
    REQUIRE(input[0] == GIVEN && names(input[1], "image") && input[2] == -1);

    /* Two steps and a map of the third over their sequence. */
    ROUTE(0, "image -> seq[number]", 8, 1, NONE, NONE);
    const int64_t *map = node(found[1]);
    REQUIRE(found[0] == 3 && map[0] == MAPPED && names(map[1], "word"));
    REQUIRE(node(map[2])[0] == 2 && node(map[3])[0] == 1);
    /* The fourth expert takes the third as a function, at types the request determines. */
    ROUTE(0, "image -> list[number]", 8, 1, NONE, NONE);
    const int64_t *applied = node(found[1]);
    REQUIRE(found[0] == 4 && applied[0] == 3 && node(applied[1])[0] == 1 && node(applied[2])[0] == 2);
    REQUIRE(names(applied[3], "word") && names(applied[4], "number"));
    ROUTE(0, "image -> seq[number]", 3, 1, NONE, NONE);
    REQUIRE(found[0] == 4 && found[1] == -1 && found[2] == 0);

    /* A shorter way installed later is the first plan, and leaves the stable one as it was. */
    add(0, "image -> seq[number]", costs + 4, 1, NONE, 5);
    ROUTE(0, "image -> seq[number]", 8, 0, NONE, NONE);
    REQUIRE(node(found[1])[0] == 4);
    ROUTE(0, "image -> seq[number]", 8, 1, NONE, NONE);
    REQUIRE(found[0] == 3 && node(found[1])[0] == MAPPED);
    ROUTE(0, "image -> seq[number]", 3, 1, NONE, NONE);
    REQUIRE(found[0] == 5 && node(found[1])[0] == 4);
    const int64_t without[] = {2};
    ROUTE(0, "image -> seq[number]", 8, 1, NONE, ALL(without));
    REQUIRE(found[0] == 5 && node(found[1])[0] == 4);

    /* Inputs that must be used. */
    const int64_t second[] = {1};
    ROUTE(0, "word word -> number", 8, 1, ALL(second), NONE);
    input = node(node(found[1])[1]);
    REQUIRE(input[0] == GIVEN && input[2] == 1);
    ROUTE(0, "word image -> number", 8, 1, ALL(second), NONE);
    REQUIRE(found[1] == -1);
}

static void prices(void) {
    int64_t plans[4], sizes[2];
    double costs[4], risks[4];
    const double rates[] = {0.01, 0, 0.001, 0, 0.5}, unknown[] = {0.01, 0, NAN, 0, 0.5};
#define PRICE_OF(expected, request, length, ...) \
    ANSWERS(expected, elisa_agent_planner_price(planner, TEXT(request), NONE, NONE, 8, length, 0, __VA_ARGS__, ALL(plans), ALL(costs), ALL(risks), ALL(nodes), ALL(sizes)))
    PRICE_OF(0, "image -> seq[number]", 2, NONE);
    REQUIRE(sizes[0] == 1 && costs[0] == 1 + 2 + 2 * 4 && risks[0] == 0);
    PRICE_OF(0, "image -> seq[number]", 5, NONE);
    REQUIRE(sizes[0] == 1 && costs[0] == 16);
    PRICE_OF(0, "image -> seq[number]", 5, ALL(rates));
    REQUIRE(sizes[0] == 2 && costs[0] == 16 && risks[0] == 0.5 && costs[1] == 23 && fabs(risks[1] - 0.015) < 1e-12);
    PRICE_OF(0, "image -> seq[number]", 5, ALL(unknown));
    REQUIRE(sizes[0] == 1 && risks[0] == 0.5);
    /* A slot is charged for each of its calls, until the fifth expert's numbers, left as they are, cost less. */
    PRICE_OF(0, "image -> list[number]", 2, NONE);
    REQUIRE(costs[0] == 8 + 2 * 4 + 1 + 2);
    PRICE_OF(0, "image -> list[number]", 5, NONE);
    REQUIRE(costs[0] == 8 + 16);
    PRICE_OF(PRICE, "image -> words", -1, NONE);
    PRICE_OF(PRICE, "image -> words", 1, rates, 2);
    ANSWERS(SMALL, elisa_agent_planner_price(planner, TEXT("image -> seq[number]"), NONE, NONE, 8, 5, 0, ALL(rates), plans, 1, costs, 1, risks, 1,
                                             ALL(nodes), ALL(sizes)));
    REQUIRE(sizes[0] == 2);
}

/* Many requests in one call, the third written wrong and the last without a route. */
static void batches(void) {
    const char *requests = "image -> words\nword word -> number\nimage ->\nimage -> seq[number]\nnumber -> image";
    const int64_t required[] = {1}, ends[] = {0, 1, 1, 1, 1};
    int64_t runs[5], plans[5];
    int32_t statuses[5];
#define ROUTES(expected, stable, room, ...) \
    ANSWERS(expected, elisa_agent_planner_routes(planner, TEXT(requests), ALL(required), __VA_ARGS__, NONE, 8, stable, ALL(runs), ALL(plans), ALL(statuses), nodes, room, found + 2, 1))
    ROUTES(0, 1, WORDS, ALL(ends));
    REQUIRE(statuses[0] == 0 && runs[0] == 1 && node(plans[0])[0] == 0);
    REQUIRE(statuses[1] == 0 && runs[1] == 3 && node(node(plans[1])[1])[2] == 1);
    REQUIRE(statuses[2] == MALFORMED && plans[2] == -1);
    REQUIRE(statuses[3] == 0 && runs[3] == 3 && node(plans[3])[0] == MAPPED);
    REQUIRE(statuses[4] == 0 && plans[4] == -1);
    /* The nodes of the first plan are among those of the fourth, listed once. */
    int first = 0;
    for (int64_t at = 0; at < found[2]; at += 2 + nodes[at + 1]) first += nodes[at] == plans[0];
    REQUIRE(first == 1);
    ROUTES(0, 0, WORDS, ALL(ends));
    REQUIRE(runs[3] == 5 && node(plans[3])[0] == 4);
    const int64_t words = found[2];
    ROUTES(SMALL, 0, (size_t)words - 1, ALL(ends));
    REQUIRE(found[2] == words);
    ROUTES(SHAPE, 0, WORDS, ends, 4);
    ANSWERS(SHAPE, elisa_agent_planner_routes(planner, TEXT("image -> words"), NONE, NONE, NONE, 8, 0, ALL(runs), ALL(plans), ALL(statuses), ALL(nodes), found + 2, 1));
}

/* Many requests priced in one call, and one for subsets of its inputs. */
static void price_batches(void) {
    const char *requests = "image -> seq[number]\n?a -> number\nword -> number";
    const int64_t lengths[] = {2, 5};
    const double rates[] = {0.01, 0, 0.001, 0, 0.5, 0.01, 0, 0.001, 0, 0.5};
    int64_t ends[6], plans[8], sizes[2];
    double costs[8], risks[8];
    int32_t statuses[3];
#define PRICES(expected, limit, room, ...) \
    ANSWERS(expected, elisa_agent_planner_prices(planner, TEXT(requests), NONE, NONE, NONE, 8, ALL(lengths), __VA_ARGS__, limit, 0, ALL(ends), plans, room, costs, room, risks, room, ALL(statuses), ALL(nodes), ALL(sizes)))
    PRICES(0, -1, 8, NONE);
    REQUIRE(statuses[0] == 0 && statuses[1] == OPEN && statuses[2] == 0 && sizes[0] == 4);
    REQUIRE(ends[0] == 1 && ends[1] == 2 && ends[2] == 2 && ends[3] == 2 && ends[5] == 4);
    REQUIRE(costs[0] == 1 + 2 + 2 * 4 && costs[1] == 16 && costs[2] == 4 && costs[3] == 4);
    found[2] = sizes[1];
    REQUIRE(node(plans[0])[0] == MAPPED && node(plans[1])[0] == 4 && plans[2] == plans[3]);
    /* With error rates every plan worth its cost, and with a limit the cheapest within it. */
    PRICES(0, -1, 8, ALL(rates));
    REQUIRE(ends[0] == 1 && ends[1] == 3 && costs[1] == 16 && risks[1] == 0.5 && costs[2] == 23);
    PRICES(0, 0.25, 8, ALL(rates));
    REQUIRE(ends[0] == 1 && ends[1] == 2 && costs[1] == 23);
    PRICES(SMALL, -1, 3, NONE);
    REQUIRE(sizes[0] == 4);
    PRICES(SHAPE, -1, 8, rates, 5);

    const int64_t optional[] = {1, 0}, both[] = {2, 2, 5, 2};
    const uint8_t masks[] = {1, 1, 0, 1, 0, 1, 1, 0};
    double subsets[4];
#define SUBSETS(expected, required, places, ...) \
    ANSWERS(expected, elisa_agent_planner_subsets(planner, TEXT("image seq[number] -> seq[number]"), required, places, NONE, 8, ALL(optional), __VA_ARGS__, ALL(both), 0, ALL(subsets)))
    SUBSETS(0, NULL, 0, ALL(masks));
    REQUIRE(subsets[0] == 0 && subsets[1] == 1 + 2 + 2 * 4 && subsets[2] == 16 && subsets[3] == 0);
    const uint8_t nothing[8] = {0};
    SUBSETS(0, NULL, 0, ALL(nothing));
    REQUIRE(isnan(subsets[0]) && isnan(subsets[3]));
    /* An input that must be used cannot be missing. */
    SUBSETS(UNKNOWN, optional, 1, ALL(masks));
    SUBSETS(SHAPE, NULL, 0, masks, 7);
}

/* Calls of one expert that the request names. */
static void calls(void) {
    int64_t plan[2];
#define CALL(expected, expert, request, excluded) \
    ANSWERS(expected, elisa_agent_planner_call(planner, expert, TEXT(request), excluded, 8, ALL(nodes), ALL(plan))); \
    found[1] = plan[0], found[2] = plan[1]
    CALL(0, 2, "word -> number", NONE);
    const int64_t *input = node(node(found[1])[1]);
    REQUIRE(input[0] == GIVEN && names(input[1], "word") && input[2] == 0);
    /* Its slot takes a route of the others, and there is none without the third. */
    CALL(0, 3, "seq[word] -> list[number]", NONE);
    REQUIRE(node(found[1])[0] == 3 && node(node(found[1])[2])[0] == 2);
    const int64_t third[] = {2};
    CALL(0, 3, "seq[word] -> list[number]", ALL(third));
    REQUIRE(plan[0] == -1 && plan[1] == 0);
    CALL(0, 2, "word -> number", ALL(third));
    REQUIRE(plan[0] == -1);
    CALL(0, 2, "image -> number", NONE);
    REQUIRE(plan[0] == -1);
    CALL(UNKNOWN, 5, "word -> number", NONE);
}

/* What is missing where a request has no plan. */
static void missing(void) {
    int64_t words[WORDS], sizes[2], pairs[8], count;
#define GAPS(arity) \
    ANSWERS(0, elisa_agent_planner_gaps(planner, TEXT("label -> number"), NONE, NONE, 8, arity, ALL(words), ALL(sizes)))
    GAPS(1);
    /* An expert from the label to the number, or to what the third expert makes a number of. */
    REQUIRE(sizes[0] == 2 && sizes[1] == 6);
    REQUIRE(words[0] == 1 && names(words[1], "label") && names(words[2], "number"));
    REQUIRE(words[3] == 1 && names(words[4], "label") && names(words[5], "word"));
    GAPS(2);
    REQUIRE(sizes[0] == 4 && sizes[1] == 14 && words[6] == 2 && words[7] == words[8] && names(words[9], "number"));
    ANSWERS(SMALL, elisa_agent_planner_gaps(planner, TEXT("label -> number"), NONE, NONE, 8, 1, words, 5, ALL(sizes)));
    ANSWERS(0, elisa_agent_planner_gaps(planner, TEXT("word -> number"), NONE, NONE, 8, 1, ALL(words), ALL(sizes)));
    REQUIRE(sizes[0] == 0 && sizes[1] == 0);

#define CONNECTORS(expected, request, most, refused) \
    ANSWERS(expected, elisa_agent_planner_connectors(planner, TEXT(request), NONE, most, refused, ALL(pairs), &count, 1))
    CONNECTORS(0, "label -> number", 2, NONE);
    REQUIRE(count == 1 && names(pairs[0], "label") && names(pairs[1], "number"));
    /* Refused, it goes by way of a word, which an expert installed makes a number of. */
    const int64_t refused[2] = {pairs[0], pairs[1]}, odd[1] = {pairs[0]};
    CONNECTORS(0, "label -> number", 2, ALL(refused));
    REQUIRE(count == 1 && names(pairs[0], "label") && names(pairs[1], "word"));
    CONNECTORS(0, "label -> number", 0, NONE);
    REQUIRE(count == -1);
    CONNECTORS(0, "word -> number", 0, NONE);
    REQUIRE(count == 0);
    CONNECTORS(SHAPE, "label -> number", 2, ALL(odd));

    /* The planner itself is as it was. */
    ROUTE(0, "label -> number", 8, 1, NONE, NONE);
    REQUIRE(found[0] == 5 && found[1] == -1);
}

/* What a repair says, the kinds of `elisa_agent_repair_next`. */
enum { REACHED, WANTED, RANKING, FOUNDING, LOST };

static uintptr_t repairing;
static int64_t step[4], words[WORDS];

static void begin(int32_t expected, const char *request, const int64_t *required, size_t inputs, int64_t attempts, int64_t missing,
                  int64_t arity, int ranked, const char *joined) {
    const int64_t limits[3] = {attempts, missing, arity};
    ANSWERS(expected, elisa_agent_repair_open(planner, TEXT(request), required, inputs, 8, ALL(limits), ranked, joined != NULL,
                                              TEXT(joined ? joined : ""), NONE, &repairing, 1));
}

static void says(int64_t kind) {
    ANSWERS(0, elisa_agent_repair_next(planner, repairing, ALL(step), ALL(words)));
    REQUIRE(step[0] == kind);
}

static void wants(const char *input, const char *output) {
    says(WANTED);
    REQUIRE(step[2] == 1 && step[3] == 3 && words[0] == 1 && names(words[1], input) && names(words[2], output));
}

static void supply(const char *contract) {
    const double cost = 1;
    int64_t count;
    ANSWERS(0, elisa_agent_planner_add(planner, TEXT(contract), &cost, 1, NONE, &count, 1));
}

/* Repairs in a planner of their own, whose experts the host makes as they are asked for. */
static void repairs(void) {
    const uintptr_t kept = planner;
    ANSWERS(0, elisa_agent_planner_open(100000, 1000, &planner, 1));
    supply("a -> b");
    supply("c -> d");

    /* The direct way refused, it wants one through what is installed. */
    begin(0, "a -> d", NONE, 10, 1, 1, 0, NULL);
    wants("a", "d");
    ANSWERS(UNASKED, elisa_agent_repair_next(planner, repairing, ALL(step), ALL(words)));
    ANSWERS(ANOTHER, elisa_agent_repair_supplied(planner, repairing));
    ANSWERS(0, elisa_agent_repair_refused(repairing));
    ANSWERS(UNASKED, elisa_agent_repair_refused(repairing));
    /* Too few words lose nothing. */
    ANSWERS(SMALL, elisa_agent_repair_next(planner, repairing, ALL(step), words, 2));
    REQUIRE(step[0] == WANTED && step[3] == 3);
    says(WANTED);
    while (!(names(words[1], "b") && names(words[2], "c"))) {
        ANSWERS(0, elisa_agent_repair_refused(repairing));
        says(WANTED);
    }
    supply("b -> c");
    ANSWERS(0, elisa_agent_repair_supplied(planner, repairing));
    says(REACHED);
    REQUIRE(step[1] >= 0 && step[3] > 0);
    elisa_agent_repair_close(repairing);

    /* The host says what each contract with two inputs or fewer is worth. */
    begin(0, "a b -> e", NONE, 1, 1, 2, 1, NULL);
    says(RANKING);
    REQUIRE(step[2] > 1);
    double worths[WORDS] = {0};
    ANSWERS(RANK, elisa_agent_repair_ranked(repairing, worths, 1));
    worths[step[2] - 1] = 1;
    const int64_t *last = words + step[3] - 4;
    const int64_t wanted[3] = {last[1], last[2], last[3]};
    REQUIRE(last[0] == 2);
    ANSWERS(0, elisa_agent_repair_ranked(repairing, worths, step[2]));
    says(WANTED);
    REQUIRE(words[0] == 2 && memcmp(words + 1, wanted, sizeof wanted) == 0);
    ANSWERS(0, elisa_agent_repair_refused(repairing));
    says(LOST);
    elisa_agent_repair_close(repairing);

    /* A medium of the host's own, joined to the goal both ways, and then to a type. */
    begin(0, "a -> f", NONE, 10, 1, 1, 0, "d");
    says(FOUNDING);
    supply("f -> hub");
    supply("hub -> f");
    ANSWERS(MALFORMED, elisa_agent_repair_founded(planner, repairing, TEXT("hub\nhub")));
    ANSWERS(0, elisa_agent_repair_founded(planner, repairing, TEXT("hub")));
    wants("d", "hub");
    supply("d -> hub");
    ANSWERS(0, elisa_agent_repair_supplied(planner, repairing));
    says(REACHED);
    elisa_agent_repair_close(repairing);

    const int64_t first[1] = {0};
    begin(REQUIRED, "a -> g", ALL(first), 10, 2, 1, 0, NULL);
    begin(OPEN, "?a -> g", NONE, 10, 1, 1, 0, NULL);
    elisa_agent_repair_close(0);
    elisa_agent_planner_close(planner);
    planner = kept;
}

static void refusals(void) {
    const double one = 1;
    add(MALFORMED, "image words", &one, 1, NONE, 5);
    add(MALFORMED, "image  -> words", &one, 1, NONE, 5);
    add(PRICE, "(a -> b) image -> words", &one, 1, NONE, 5);
    ROUTE(MALFORMED, "image -> ", 8, 1, NONE, NONE);
    ROUTE(MALFORMED, "(image -> words) -> words", 8, 1, NONE, NONE);
    ROUTE(OPEN, "?a -> words", 8, 1, NONE, NONE);
    const int64_t absent[] = {5};
    ROUTE(UNKNOWN, "image -> words", 8, 1, ALL(absent), NONE);
    ROUTE(UNKNOWN, "image -> words", 8, 1, NONE, ALL(absent));
    int64_t length;
    uint8_t name[4];
    ANSWERS(UNKNOWN, elisa_agent_planner_type(planner, 1000, ALL(name), &length, 1));
    ANSWERS(SMALL, elisa_agent_planner_type(planner, 0, ALL(name), &length, 1));
    REQUIRE(length == 5);
    ANSWERS(SMALL, elisa_agent_planner_route(planner, TEXT("image -> words"), NONE, NONE, 8, 1, nodes, 3, ALL(found)));
    REQUIRE(found[2] > 3);
    ANSWERS(SHAPE, elisa_agent_planner_route(planner, TEXT("image -> words"), NONE, NONE, 8, 1, ALL(nodes), found, 2));

    /* A planner that may do little says so, and goes on. */
    uintptr_t careful;
    int64_t count;
    ANSWERS(0, elisa_agent_planner_open(4, 100, &careful, 1));
    const double costs[] = {1, 1, 1, 1, 1, 1};
    ANSWERS(0, elisa_agent_planner_add(careful, TEXT("a -> b\nb -> c\nc -> d\nd -> e\ne -> f\nf -> g"), ALL(costs), NONE, &count, 1));
    ANSWERS(EXCEEDED, elisa_agent_planner_route(careful, TEXT("a -> g"), NONE, NONE, 8, 0, ALL(nodes), ALL(found)));
    ANSWERS(0, elisa_agent_planner_route(careful, TEXT("e -> g"), NONE, NONE, 8, 0, ALL(nodes), ALL(found)));
    REQUIRE(found[1] >= 0);
    elisa_agent_planner_close(careful);
}

/* The experts of a folder say themselves what they take and give. */
static void libraries(const char *program, const char *folder) {
    uint8_t paths[4096];
    int64_t sizes[2];
    ANSWERS(FOLDER, elisa_agent_planner_add_folder(planner, program, ALL(paths), ALL(sizes)));
    ANSWERS(SMALL, elisa_agent_planner_add_folder(planner, folder, NONE, ALL(sizes)));
    REQUIRE(sizes[0] == 2 && sizes[1] > 0);
    ANSWERS(0, elisa_agent_planner_add_folder(planner, folder, ALL(paths), ALL(sizes)));
    REQUIRE(strstr((const char *)paths, "described.so") && strstr((const char *)paths + strlen((const char *)paths) + 1, "doubling.so"));
    ROUTE(0, "example.value -> example.doubled", 8, 1, NONE, NONE);
    REQUIRE(found[0] == 7 && node(found[1])[0] == 6 && node(node(found[1])[1])[0] == 5);
    ROUTE(0, "seq[example.value] -> seq[example.doubled]", 8, 1, NONE, NONE);
    REQUIRE(node(found[1])[0] == MAPPED);
}

int main(int count, char **arguments) {
    REQUIRE(count == 2);
    ANSWERS(0, elisa_agent_planner_open(1000000, 1000, &planner, 1));
    routes();
    prices();
    batches();
    price_batches();
    calls();
    missing();
    repairs();
    refusals();
    libraries(arguments[0], arguments[1]);
    elisa_agent_planner_close(planner);
    elisa_agent_planner_close(0);
    return 0;
}
