/* Writes down attempts and refusals of an acquirer and finds them again, through elisa_agent.h alone:
 * histories STORE, a path where no file is. */
#include <math.h>
#include <string.h>

#include "elisa_agent.h"
#include "require.h"

enum { MISSING = 9, SHAPE = 20, SMALL = 162, UNREADABLE = 248, REFERENCE = 71, PAGE = 2 };

#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1
#define ALL(array) array, sizeof(array) / sizeof *(array)
#define PLACE CHANNEL, BYTES("contract"), BYTES("host")
#define CHANNEL BYTES("records")

static const char *path;

static uintptr_t opened(void) {
    uintptr_t history;
    ANSWERS(0, elisa_agent_history_open(path, PLACE, PAGE, &history, 1));
    return history;
}

/* The answers for the keys a, b and a key with a zero byte in it. */
static int refused(uintptr_t history) {
    static const int64_t ends[] = {1, 2, 4};
    uint8_t answers[] = {7, 7, 7};
    ANSWERS(0, elisa_agent_history_refused(history, (const uint8_t *)"abc", 4, ends, 3, ALL(answers)));
    return answers[0] * 100 + answers[1] * 10 + answers[2];
}

static void written(const char *payload) {
    uint64_t place;
    uint8_t reference[REFERENCE];
    ANSWERS(0, elisa_agent_record_append(path, CHANNEL, BYTES("contract"), (const uint8_t *)payload, strlen(payload), BYTES("host"), 1.5, NULL, 0,
                                         -1.0, NULL, 0, &place, 1, ALL(reference)));
}

/* The key that an earlier version filed the same attempt under. */
static void keyed(void) {
    static const char expected[] =
        "{\"confidence\":\"0x1.0000000000000p-2\",\"context\":\"a \\\"b\\\"\\n\",\"contract\":{\"inputs\":[\"x\",\"list[y]\"],\"output\":\"z\",\"relevant\":"
        "[[],[1,0]],\"slots\":[[[],\"q\"],[[\"p\",\"r\"],\"s\"]]},\"screening\":\"1/20\",\"tolerance\":\"0x1.999999999999ap-5\",\"version\":1}";
    static const int64_t ends[] = {1, 8, 9, 10, 11, 12, 13}, inputs[] = {2, 0, 2}, marked[] = {0, 2}, wrong[] = {2, 0, 1};
    static const uint64_t marks[] = {1, 0}, far[] = {1, 2};
    static const double rates[] = {0.05, 0.25}, endless[] = {0.05, INFINITY};
    uint8_t key[sizeof expected];
    int64_t size;
#define KEY(inputs, marks, rates, spent, room) \
    elisa_agent_history_key(BYTES("a \"b\"\n"), BYTES("xlist[y]zqprs"), ALL(ends), ALL(inputs), ALL(marks), ALL(marked), ALL(rates), BYTES(spent), &size, 1, key, room)
    ANSWERS(SMALL, KEY(inputs, marks, rates, "1/20", 10));
    ANSWERS(0, KEY(inputs, marks, rates, "1/20", sizeof key));
    REQUIRE(size == sizeof expected - 1 && memcmp(key, expected, size) == 0);
    ANSWERS(SHAPE, KEY(wrong, marks, rates, "1/20", sizeof key));
    ANSWERS(SHAPE, KEY(inputs, far, rates, "1/20", sizeof key));
    ANSWERS(SHAPE, KEY(inputs, marks, endless, "1/20", sizeof key));
    ANSWERS(SHAPE, KEY(inputs, marks, rates, "a", sizeof key));
}

int main(int count, char **words) {
    uint64_t receipt[5], decision, counts[3], freed;
    uint8_t attempt[REFERENCE], again[REFERENCE], first[REFERENCE], second[REFERENCE], keys[8], data[1024];
    int64_t size, ends[PAGE];
    uintptr_t history, other;
    static const uint64_t pairs[] = {0, 1, 2, 10};
    REQUIRE(count == 2);
    path = words[1];
    keyed();
    ANSWERS(0, elisa_agent_store_create(path, 7, 1, 1 << 20, receipt, 5));
    ANSWERS(0, elisa_agent_records_open(path, CHANNEL));
    ANSWERS(SHAPE, elisa_agent_history_open(path, PLACE, 0, &history, 1));
    ANSWERS(SHAPE, elisa_agent_history_open(path, CHANNEL, BYTES("no type("), BYTES("host"), PAGE, &history, 1));
    history = opened();
    REQUIRE(refused(history) == 0);

    /* No two attempts share a decision, not even at one key. */
    ANSWERS(0, elisa_agent_history_attempt(history, BYTES("a"), &decision, 1, ALL(attempt)));
    REQUIRE(decision == 0);
    ANSWERS(0, elisa_agent_history_attempt(history, BYTES("a"), &decision, 1, ALL(again)));
    REQUIRE(decision == 1 && memcmp(attempt, again, REFERENCE) != 0);
    REQUIRE(refused(history) == 0);

    ANSWERS(0, elisa_agent_history_remember(history, BYTES("a"), ALL(attempt), 64, ALL(pairs), 2, BYTES("1/40"), ALL(first)));
    ANSWERS(0, elisa_agent_record_payload(path, CHANNEL, ALL(first), &size, 1, ALL(data)));
    static const char entry[] = "{\"cases\":64,\"key\":\"61\",\"kind\":\"refusal\",\"level\":\"1/40\",\"pairs\":[[0,1],[2,10]],\"threshold\":2}";
    REQUIRE(size == sizeof entry - 1 && memcmp(data, entry, size) == 0);
    ANSWERS(SHAPE, elisa_agent_history_remember(history, BYTES("b"), ALL(attempt), 64, ALL(pairs), 3, BYTES("1/40"), ALL(second)));
    ANSWERS(SHAPE, elisa_agent_history_remember(history, BYTES("b"), ALL(attempt), 10, ALL(pairs), 1, BYTES("1/40"), ALL(second)));
    ANSWERS(SHAPE, elisa_agent_history_remember(history, BYTES("b"), ALL(attempt), 64, ALL(pairs), 1, BYTES("1\""), ALL(second)));
    memset(again + 7, 'f', REFERENCE - 7);
    ANSWERS(MISSING, elisa_agent_history_remember(history, BYTES("b"), ALL(again), 64, ALL(pairs), 1, BYTES("1/40"), ALL(second)));
    REQUIRE(refused(history) == 100);

    /* Another reader finds the refusal. Of three it knows the two used last. */
    other = opened();
    REQUIRE(refused(other) == 100);
    ANSWERS(0, elisa_agent_history_remember(other, (const uint8_t *)"c", 2, ALL(attempt), 64, ALL(pairs), 1, BYTES("1/40"), ALL(second)));
    REQUIRE(refused(history) == 101);
    ANSWERS(0, elisa_agent_history_remember(other, BYTES("b"), ALL(attempt), 64, ALL(pairs), 1, BYTES("1/40"), ALL(second)));
    REQUIRE(refused(history) == 11);
    ANSWERS(0, elisa_agent_history_place(history, counts, 3));
    REQUIRE(counts[0] == 2 && counts[1] == 3 && counts[2] == 5);
    ANSWERS(SMALL, elisa_agent_history_known(history, keys, 2, ALL(ends)));
    ANSWERS(0, elisa_agent_history_known(history, ALL(keys), ALL(ends)));
    REQUIRE(ends[0] == 1 && ends[1] == 3 && memcmp(keys, "bc", 3) == 0);

    /* A refusal whose record is gone does not stand. */
    ANSWERS(0, elisa_agent_record_remove(path, CHANNEL, ALL(second), &freed, 1));
    REQUIRE(freed > 0 && refused(history) == 1);

    /* A record that no history writes is said once, and the next call goes on behind it. */
    static const int64_t end = 1;
    uint8_t answer = 7;
    written("{\"kind\":\"refusal\"}");
    written("{\"kind\":\"refusal\",\"key\":\"62\"}");
    ANSWERS(UNREADABLE, elisa_agent_history_refused(history, BYTES("b"), &end, 1, &answer, 1));
    ANSWERS(0, elisa_agent_history_refused(history, BYTES("b"), &end, 1, &answer, 1));
    REQUIRE(answer == 1);
    for (int turn = 0; turn < 200; turn++)
        REQUIRE(refused(history) == 11);
    elisa_agent_history_close(other);
    elisa_agent_history_close(history);
    elisa_agent_history_close(0);
    puts("histories: ok");
    return 0;
}
