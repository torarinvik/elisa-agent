/* Finds and follows routes between types through elisa_agent.h alone: follow EXPERTS, a folder that holds
 * doubling.elisa and ../described.elisa built as libraries. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { SMALL = 7, SHAPE = 20, FOLDER = 31, FAILED = 35, MALFORMED = 90, EXPERTS = 2, TYPES = 3 };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)
#define ANSWERS(expected, call)                                                          \
    do {                                                                                 \
        int32_t status = (call);                                                         \
        if (status != (expected)) {                                                      \
            fprintf(stderr, "line %d: %s\n", __LINE__, elisa_agent_status_text(status)); \
            exit(1);                                                                     \
        }                                                                                \
    } while (0)
/* A whole array as the two arguments a view takes. */
#define ALL(array) (array), sizeof(array) / sizeof *(array)

static int64_t type(const uint64_t *numbers, const uint8_t *bytes, const uint64_t *size, const char *name) {
    int64_t handle;
    ANSWERS(0, elisa_agent_experts_type(numbers, size[0], bytes, size[1], (const uint8_t *)name, strlen(name), &handle, 1));
    return handle;
}

int main(int count, char **arguments) {
    REQUIRE(count == 2);
    uint64_t size[4], open;
    ANSWERS(FOLDER, elisa_agent_experts_find(arguments[0], NULL, 0, NULL, 0, ALL(size)));
    ANSWERS(SMALL, elisa_agent_experts_find(arguments[1], NULL, 0, NULL, 0, ALL(size)));
    REQUIRE(size[2] == EXPERTS && size[3] == TYPES);
    uint64_t *numbers = malloc(size[0] * sizeof *numbers);
    uint8_t *bytes = malloc(size[1]);
    REQUIRE(numbers && bytes);
    ANSWERS(0, elisa_agent_experts_find(arguments[1], numbers, size[0], bytes, size[1], ALL(size)));
    int64_t value = type(numbers, bytes, size, "example.value"), byte = type(numbers, bytes, size, "example.byte");
    int64_t twice = type(numbers, bytes, size, "example.doubled");
    REQUIRE(value >= 0 && byte >= 0 && twice >= 0 && type(numbers, bytes, size, "example.none") == -1);

    int64_t path[EXPERTS], found[2];
    ANSWERS(0, elisa_agent_route_find(numbers, size[0], bytes, size[1], value, twice, 3, ALL(path), ALL(found)));
    REQUIRE(found[0] == 3 && found[1] == 2 && path[0] == 0 && path[1] == 1);
    ANSWERS(SMALL, elisa_agent_route_find(numbers, size[0], bytes, size[1], value, twice, 3, path, 1, ALL(found)));
    ANSWERS(0, elisa_agent_route_find(numbers, size[0], bytes, size[1], value, twice, 2, ALL(path), ALL(found)));
    REQUIRE(found[0] == -1 && found[1] == 0);
    ANSWERS(0, elisa_agent_route_find(numbers, size[0], bytes, size[1], twice, value, 100, ALL(path), ALL(found)));
    REQUIRE(found[0] == -1);
    ANSWERS(MALFORMED, elisa_agent_route_find(numbers, size[0], bytes, size[1], -1, value, 100, ALL(path), ALL(found)));
    ANSWERS(MALFORMED, elisa_agent_route_find(numbers, size[0] - 1, bytes, size[1], value, twice, 3, ALL(path), ALL(found)));

    ANSWERS(0, elisa_agent_experts_keep(EXPERTS, &open, 1));
    /* Three messages, the second of two bytes, along the route of two experts, then a budget for two of them. */
    const uint8_t payload[4] = {5, 6, 7, 101};
    const int64_t ends[3] = {1, 3, 4};
    const double unjudged[3] = {-1, -1, -1}, judged[3] = {1, 0.5, -1};
    int64_t confirmed[EXPERTS] = {0}, lengths[3], choices[3], spent[3];
    double paid[EXPERTS] = {0};
    uint8_t answers[3];
    ANSWERS(0, elisa_agent_route_run(numbers, size[0], bytes, size[1], 1, value, twice, 100, 0.6, 8, 1, ALL(confirmed), ALL(paid), ALL(payload),
                                     ALL(ends), ALL(unjudged), ALL(answers), ALL(lengths), ALL(choices), ALL(spent)));
    REQUIRE(answers[0] == 10 && answers[1] == 12 && lengths[0] == 1 && lengths[1] == 1 && lengths[2] == 0);
    REQUIRE(spent[0] == 9 && spent[1] == 6 && spent[2] == 2);
    ANSWERS(0, elisa_agent_route_run(numbers, size[0], bytes, size[1], 1, value, twice, 7, 0.4, 8, 1, ALL(confirmed), ALL(paid), ALL(payload),
                                     ALL(ends), ALL(unjudged), ALL(answers), ALL(lengths), ALL(choices), ALL(spent)));
    REQUIRE(spent[0] == 6 && lengths[2] == 0 && choices[2] == -1);

    /* One expert at a time learns from the rewards. A failure leaves what was learned alone. */
    ANSWERS(0, elisa_agent_route_run(numbers, size[0], bytes, size[1], 0, value, byte, 100, 0.5, 8, 1, ALL(confirmed), ALL(paid), ALL(payload),
                                     ALL(ends), ALL(judged), ALL(answers), ALL(lengths), ALL(choices), ALL(spent)));
    REQUIRE(answers[0] == 5 && answers[1] == 6 && answers[2] == 101 && choices[0] == 0);
    REQUIRE(confirmed[0] == 2 && confirmed[1] == 0 && paid[0] == 1.5);
    const uint8_t refused[1] = {200};
    ANSWERS(FAILED, elisa_agent_route_run(numbers, size[0], bytes, size[1], 0, byte, twice, 100, 0.5, 8, 1, ALL(confirmed), ALL(paid), ALL(refused),
                                          ends, 1, judged, 1, answers, 1, lengths, 1, choices, 1, ALL(spent)));
    ANSWERS(SHAPE, elisa_agent_route_run(numbers, size[0], bytes, size[1], 0, byte, twice, 100, 0.5, 8, 1, ALL(confirmed), ALL(paid), ALL(refused),
                                         ends, 1, judged, 1, answers, 1, lengths, 2, choices, 1, ALL(spent)));
    REQUIRE(confirmed[0] == 2 && confirmed[1] == 0 && paid[0] == 1.5);
    ANSWERS(0, elisa_agent_experts_keep(0, &open, 1));
    REQUIRE(open == 0);
    free(numbers);
    free(bytes);
    return 0;
}
