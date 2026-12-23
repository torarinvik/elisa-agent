/* Keeps records beside an agent's memory, and finds out what a damaged store still holds, through elisa_agent.h
 * alone: records STORE, a path where no file is. */
#include <string.h>

#include "elisa_agent.h"
#include "require.h"

enum { CORRUPT = 1, RETAINED = 8, MISSING = 9, SHAPE = 20, ABSENT = 161, SMALL = 162, RECEIPT = 5, REFERENCE = 71, COUNT = 40 };

#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1
#define CHANNEL BYTES("records")

static const char *path;

static int32_t append(const char *payload, const uint8_t *parents, size_t count, double confidence, const uint8_t *replaced,
                      uint64_t *place, uint8_t *reference) {
    return elisa_agent_record_append(path, CHANNEL, BYTES("sha256:"
                                                          "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"),
                                     (const uint8_t *)payload, strlen(payload), BYTES("a \"maker\""), 1.5, parents,
                                     count * REFERENCE, confidence, replaced, replaced ? REFERENCE : 0, place, 1, reference,
                                     REFERENCE);
}

static void changed(const char *file, long from_end, int start) {
    FILE *stream = fopen(file, "r+b");
    REQUIRE(stream && fseek(stream, start >= 0 ? start : from_end, start >= 0 ? SEEK_SET : SEEK_END) == 0);
    int byte = fgetc(stream);
    REQUIRE(byte != EOF && fseek(stream, -1, SEEK_CUR) == 0 && fputc(byte ^ 1, stream) != EOF && fclose(stream) == 0);
}

int main(int count, char **words) {
    uint64_t receipt[RECEIPT], found[RECEIPT], place, again, places[16], freed, counts[2];
    uint8_t first[REFERENCE], second[REFERENCE], third[REFERENCE], same[REFERENCE], references[16 * REFERENCE], data[8192];
    int64_t size, ends[16], page[2];
    REQUIRE(count == 2);
    path = words[1];
    ANSWERS(0, elisa_agent_store_create(path, 7, 1, 1 << 20, receipt, RECEIPT));
    ANSWERS(0, elisa_agent_records_open(path, CHANNEL));
    ANSWERS(0, elisa_agent_records_open(path, CHANNEL));

    ANSWERS(0, append("seen", NULL, 0, -1.0, NULL, &place, first));
    REQUIRE(place == 1 && memcmp(first, "sha256:", 7) == 0);
    ANSWERS(0, append("seen", NULL, 0, -1.0, NULL, &again, same));
    REQUIRE(again == 1 && memcmp(first, same, REFERENCE) == 0);
    ANSWERS(0, append("concluded", first, 1, 0.25, NULL, &place, second));
    memcpy(references, first, REFERENCE);
    memcpy(references + REFERENCE, second, REFERENCE);
    ANSWERS(MISSING, append("corrected", first, 1, 1.0, second, &place, third));
    ANSWERS(0, append("corrected", references, 2, 1.0, second, &place, third));
    REQUIRE(place == 3);
    memset(same + 7, 'f', REFERENCE - 7);
    ANSWERS(MISSING, append("unfounded", same, 1, 1.0, NULL, &place, references));
    ANSWERS(SHAPE, append("too sure", NULL, 0, 1.5, NULL, &place, references));

    ANSWERS(0, elisa_agent_record_payload(path, CHANNEL, second, REFERENCE, &size, 1, data, sizeof data));
    REQUIRE(size == 9 && memcmp(data, "concluded", 9) == 0);
    ANSWERS(SMALL, elisa_agent_record_payload(path, CHANNEL, second, REFERENCE, &size, 1, data, 8));
    REQUIRE(size == 9);
    ANSWERS(ABSENT, elisa_agent_record_payload(path, CHANNEL, same, REFERENCE, &size, 1, data, sizeof data));
    ANSWERS(ABSENT, elisa_agent_record_read(path, CHANNEL, same, REFERENCE, &size, 1, data, sizeof data));
    ANSWERS(0, elisa_agent_record_read(path, CHANNEL, second, REFERENCE, &size, 1, data, sizeof data));
    static const char start[] = "{\"confidence\":0.25,\"observed_at\":1.5,\"parents\":[\"sha256:";
    REQUIRE((size_t)size > sizeof start && memcmp(data, start, sizeof start - 1) == 0);

    ANSWERS(RETAINED, elisa_agent_record_remove(path, CHANNEL, first, REFERENCE, &freed, 1));
    ANSWERS(0, elisa_agent_record_remove(path, CHANNEL, same, REFERENCE, &freed, 1));
    REQUIRE(freed == 0);
    ANSWERS(0, elisa_agent_record_remove(path, CHANNEL, third, REFERENCE, &freed, 1));
    REQUIRE(freed > 9);

    /* A memory in the same file and the records do not hinder one another. */
    uintptr_t memory;
    int64_t kept, step, listed = 0;
    ANSWERS(0, elisa_agent_memory_open(path, -1, -1, 0, -1, &memory, 1));
    ANSWERS(0, elisa_agent_memory_channel(memory, BYTES("seen"), 0, 1, &kept, 1));
    for (int number = 0; number < COUNT; number++) {
        char payload[32];
        REQUIRE(snprintf(payload, sizeof payload, "number %d", number) > 0);
        ANSWERS(0, append(payload, second, number % 2, 1.0, NULL, &place, same));
        ANSWERS(0, elisa_agent_memory_write(memory, kept, (const uint8_t *)payload, strlen(payload), 0, NULL, 0));
        ANSWERS(0, elisa_agent_memory_advance(memory, &step, 1));
    }
    elisa_agent_memory_close(memory);
    REQUIRE(step == COUNT);
    for (uint64_t after = 0;; after = places[page[0] - 1]) {
        ANSWERS(0, elisa_agent_records_page(path, CHANNEL, after, places, 16, references, sizeof references, ends, 16, data,
                                            sizeof data, page, 2));
        if (page[0] == 0)
            break;
        REQUIRE(page[1] == ends[page[0] - 1] && places[0] > after && data[page[1] - 1] == '}');
        listed += page[0];
    }
    REQUIRE(listed == COUNT + 2);
    ANSWERS(SMALL, elisa_agent_records_page(path, CHANNEL, 0, places, 16, references, sizeof references, ends, 16, data, 10,
                                            page, 2));

    /* The last snapshot's directory is damaged, then the root of the last, then both roots. */
    char copy[1024];
    ANSWERS(0, elisa_agent_store_check(path, receipt, RECEIPT, counts, 2));
    REQUIRE(counts[0] == receipt[4] && counts[1] > 0 && receipt[3] == COUNT);
    REQUIRE(snprintf(copy, sizeof copy, "%s.whole", path) < (int)sizeof copy);
    ANSWERS(0, elisa_agent_store_recover(path, copy, found, RECEIPT));
    REQUIRE(memcmp(found, receipt, sizeof found) == 0);
    changed(path, -9, -1);
    ANSWERS(CORRUPT, elisa_agent_store_check(path, found, RECEIPT, counts, 2));
    ANSWERS(CORRUPT, elisa_agent_store_inspect(path, found, RECEIPT));
    REQUIRE(snprintf(copy, sizeof copy, "%s.earlier", path) < (int)sizeof copy);
    ANSWERS(0, elisa_agent_store_recover(path, copy, found, RECEIPT));
    REQUIRE(found[1] == receipt[1] - 1 && found[3] == COUNT - 1);
    ANSWERS(0, elisa_agent_store_check(copy, found, RECEIPT, counts, 2));
    ANSWERS(0, elisa_agent_memory_open(copy, -1, -1, 0, -1, &memory, 1));
    ANSWERS(0, elisa_agent_memory_channel(memory, BYTES("seen"), 0, 1, &kept, 1));
    ANSWERS(0, elisa_agent_memory_at(memory, kept, COUNT - 2, &size, 1, data, sizeof data));
    REQUIRE(size == 9 && memcmp(data, "number 38", 9) == 0);
    elisa_agent_memory_close(memory);
    changed(path, 0, 20);
    changed(path, 0, 84);
    REQUIRE(snprintf(copy, sizeof copy, "%s.never", path) < (int)sizeof copy);
    REQUIRE(elisa_agent_store_recover(path, copy, found, RECEIPT) != 0);
    puts("records: ok");
    return 0;
}
