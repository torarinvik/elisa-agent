/* Checks which name the line they fail on and end the program, and the most memory it held. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>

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

/* In bytes. */
static inline int64_t most_held(void) {
    struct rusage usage;
    REQUIRE(getrusage(RUSAGE_SELF, &usage) == 0);
#ifdef __APPLE__
    return usage.ru_maxrss;
#else
    return 1024 * (int64_t)usage.ru_maxrss;
#endif
}
