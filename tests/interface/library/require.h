/* Checks which name the line they fail on and end the program. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)
#define ANSWERS(expected, call)                                                              \
    do {                                                                                     \
        int32_t status = (call);                                                             \
        if (status != (expected)) {                                                          \
            fprintf(stderr, "line %d: %s\n", __LINE__, elisa_agent_status_text(status)); \
            exit(1);                                                                         \
        }                                                                                    \
    } while (0)
