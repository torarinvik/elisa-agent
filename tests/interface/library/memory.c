/* Keeps working memory through elisa_agent.h alone, with and without a store: memory STORE, a path where no file is. */
#include <signal.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

#include "elisa_agent.h"
#include "require.h"

enum { CONFLICT = 3, STORAGE = 4, SHAPE = 20, REFUSED = 160, ABSENT = 161, SMALL = 162, FULLPAD = 163, RECEIPT = 5, COLUMNS = 9 };

#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1

static uintptr_t opened(const char *path, int64_t entries, int64_t history) {
    uintptr_t memory;
    ANSWERS(0, elisa_agent_memory_open(path, -1, entries, history, 2, &memory, 1));
    return memory;
}

static int64_t channel(uintptr_t memory, const char *name, int64_t limit, uint32_t paged) {
    int64_t number;
    ANSWERS(0, elisa_agent_memory_channel(memory, (const uint8_t *)name, strlen(name), limit, paged, &number, 1));
    return number;
}

static int64_t now(uintptr_t memory) {
    int64_t step;
    ANSWERS(0, elisa_agent_memory_step(memory, &step, 1));
    return step;
}

static void write_number(uintptr_t memory, int64_t kept, int64_t value) {
    ANSWERS(0, elisa_agent_memory_write(memory, kept, (const uint8_t *)&value, sizeof value, 0, NULL, 0));
}

static int64_t read_number(uintptr_t memory, int64_t kept, int64_t step) {
    int64_t size, value;
    ANSWERS(0, elisa_agent_memory_at(memory, kept, step, &size, 1, (uint8_t *)&value, sizeof value));
    REQUIRE(size == sizeof value);
    return value;
}

static int64_t advanced(uintptr_t memory) {
    int64_t step;
    ANSWERS(0, elisa_agent_memory_advance(memory, &step, 1));
    return step;
}

/* A channel serves its last steps, whether it is kept in memory or in a store. */
static void served(uintptr_t memory, uint32_t paged) {
    int64_t kept = channel(memory, "kept", 3, paged), size, written[4], ends[4], counts[2], found;
    uint8_t data[64];
    int64_t first = now(memory);
    for (int64_t step = first; step < first + 6; step++) {
        write_number(memory, kept, 10 * step);
        ANSWERS(REFUSED, elisa_agent_memory_write(memory, kept, BYTES("again"), 0, NULL, 0));
        REQUIRE(read_number(memory, kept, step) == 10 * step);
        if (step == first + 1)
            ANSWERS(0, elisa_agent_memory_pin(memory, kept, step));
        REQUIRE(advanced(memory) == step + 1);
    }
    int64_t last = first + 6;
    REQUIRE(read_number(memory, kept, last - 2) == 10 * (last - 2));
    REQUIRE(read_number(memory, kept, first + 1) == 10 * (first + 1));
    ANSWERS(ABSENT, elisa_agent_memory_at(memory, kept, first, &size, 1, data, sizeof data));
    ANSWERS(ABSENT, elisa_agent_memory_at(memory, kept, last, &size, 1, data, sizeof data));
    ANSWERS(ABSENT, elisa_agent_memory_at(memory, kept, -5, &size, 1, data, sizeof data));
    ANSWERS(0, elisa_agent_memory_release(memory, kept, first + 1));
    ANSWERS(ABSENT, elisa_agent_memory_at(memory, kept, first + 1, &size, 1, data, sizeof data));

    ANSWERS(0, elisa_agent_memory_recent(memory, kept, 3, written, 4, ends, 4, data, sizeof data, counts, 2));
    REQUIRE(counts[0] == 2 && counts[1] == 16 && written[0] == last - 2 && written[1] == last - 1 && ends[0] == 8 && ends[1] == 16);
    ANSWERS(SMALL, elisa_agent_memory_recent(memory, kept, 3, written, 4, ends, 4, data, 15, counts, 2));
    REQUIRE(counts[0] == 2 && counts[1] == 16);
    ANSWERS(SMALL, elisa_agent_memory_at(memory, kept, last - 1, &size, 1, data, 7));
    REQUIRE(size == 8);
    ANSWERS(ABSENT, elisa_agent_memory_recent(memory, kept, 9, written, 4, ends, 4, data, sizeof data, counts, 2));

    int64_t named = channel(memory, "named", 0, paged);
    ANSWERS(0, elisa_agent_memory_write(memory, named, BYTES("red"), 1, BYTES("colour")));
    int64_t red = now(memory);
    advanced(memory);
    ANSWERS(0, elisa_agent_memory_write(memory, named, BYTES("tall"), 1, BYTES("size")));
    advanced(memory);
    ANSWERS(0, elisa_agent_memory_newest(memory, named, BYTES("colour"), &found, 1));
    REQUIRE(found == red);
    ANSWERS(ABSENT, elisa_agent_memory_newest(memory, named, BYTES("weight"), &found, 1));

    ANSWERS(SHAPE, elisa_agent_memory_channel(memory, BYTES("kept"), 0, paged, &found, 1));
    ANSWERS(SHAPE, elisa_agent_memory_write(memory, 9, BYTES("nowhere"), 0, NULL, 0));
}

static void noted(uintptr_t memory) {
    uint8_t value[8];
    int64_t age, size;
    ANSWERS(0, elisa_agent_memory_note(memory, BYTES("goal"), BYTES("door"), 2));
    ANSWERS(0, elisa_agent_memory_note(memory, BYTES("held"), BYTES("key"), -1));
    ANSWERS(FULLPAD, elisa_agent_memory_note(memory, BYTES("more"), BYTES("lamp"), -1));
    ANSWERS(0, elisa_agent_memory_note(memory, BYTES("held"), BYTES("a map"), -1));
    advanced(memory);
    ANSWERS(0, elisa_agent_memory_recall(memory, BYTES("goal"), &age, 1, &size, 1, value, sizeof value));
    REQUIRE(age == 1 && size == 4 && memcmp(value, "door", 4) == 0);
    advanced(memory);
    ANSWERS(ABSENT, elisa_agent_memory_recall(memory, BYTES("goal"), &age, 1, &size, 1, value, sizeof value));
    ANSWERS(0, elisa_agent_memory_recall(memory, BYTES("held"), &age, 1, &size, 1, value, sizeof value));
    REQUIRE(age == 2 && size == 5 && memcmp(value, "a map", 5) == 0);
    ANSWERS(0, elisa_agent_memory_forget(memory, BYTES("held")));
    ANSWERS(ABSENT, elisa_agent_memory_recall(memory, BYTES("held"), &age, 1, &size, 1, value, sizeof value));
}

static void created(const char *path) {
    uint64_t receipt[RECEIPT];
    ANSWERS(0, elisa_agent_store_create(path, 7, 1, 1 << 24, receipt, RECEIPT));
}

/* The host's own rule lets the pages go that it scores highest. */
static void ruled(const char *path) {
    int64_t count, pages[4 * COLUMNS], counts[6];
    double scores[4];
    uintptr_t memory = opened(path, 3, 8);
    int64_t kept = channel(memory, "ruled", 0, 1);
    ANSWERS(0, elisa_agent_memory_rule(memory, 2));
    for (int64_t step = 0; step < 20; step++) {
        write_number(memory, kept, step);
        for (;;) {
            ANSWERS(0, elisa_agent_memory_owed(memory, &count, 1));
            if (count < 0)
                break;
            REQUIRE(count <= 4);
            ANSWERS(SHAPE, elisa_agent_memory_score(memory, scores, (size_t)count + 1));
            ANSWERS(0, elisa_agent_memory_candidates(memory, pages, (size_t)count * COLUMNS));
            for (int64_t place = 0; place < count; place++)
                scores[place] = (double)pages[COLUMNS * place + 1];
            ANSWERS(0, elisa_agent_memory_score(memory, scores, (size_t)count));
        }
        advanced(memory);
    }
    ANSWERS(0, elisa_agent_memory_paging(memory, counts, 6));
    REQUIRE(counts[0] == 24 && counts[1] == 3 && counts[3] == 0);
    REQUIRE(read_number(memory, kept, now(memory) - 20) == 0);
    ANSWERS(0, elisa_agent_memory_paging(memory, counts, 6));
    REQUIRE(counts[3] == 0);
    REQUIRE(read_number(memory, kept, now(memory) - 5) == 15);
    ANSWERS(0, elisa_agent_memory_paging(memory, counts, 6));
    REQUIRE(counts[3] == 1);
    elisa_agent_memory_close(memory);
}

/* Pages that are read in the same steps are fetched together. */
static void fetched_ahead(const char *path) {
    int64_t misses[2], counts[6];
    for (int turn = 0; turn < 2; turn++) {
        uintptr_t memory = opened(path, 8, 0);
        int64_t kept = channel(memory, turn ? "fetched" : "alone", 0, 1), first = now(memory);
        ANSWERS(SHAPE, elisa_agent_memory_ahead(memory, 8, 1.5, 2, 100, 16));
        ANSWERS(0, elisa_agent_memory_ahead(memory, turn ? 8 : 0, 0.5, 2, 100, 16));
        for (int64_t step = first; step < first + 200; step++) {
            write_number(memory, kept, step);
            if (step >= first + 40 && step % 20 == 0)
                for (int64_t old = 3; old < 18; old += 7)
                    REQUIRE(read_number(memory, kept, first + old) == first + old);
            advanced(memory);
        }
        ANSWERS(0, elisa_agent_memory_paging(memory, counts, 6));
        misses[turn] = counts[3];
        REQUIRE((counts[4] > 0) == turn);
        elisa_agent_memory_close(memory);
    }
    REQUIRE(misses[0] == 24 && misses[1] == 12);
}

/* Many whole steps go in one transaction. */
static void stepped(const char *path) {
    uintptr_t memory = opened(path, 4, 0);
    int64_t kept = channel(memory, "steps", 100, 1), sizes[2 * 50], values[50], step, first = now(memory);
    for (int place = 0; place < 50; place++) {
        values[place] = 7 * place;
        sizes[2 * place] = sizeof values[0];
        sizes[2 * place + 1] = -1;
    }
    ANSWERS(0, elisa_agent_memory_steps(memory, sizes, 100, (const uint8_t *)values, sizeof values, &step, 1));
    REQUIRE(step == first + 50);
    REQUIRE(read_number(memory, kept, first) == 0 && read_number(memory, kept, first + 49) == 7 * 49);
    elisa_agent_memory_close(memory);
}

/* A writer killed at any time leaves the steps it was told of, and at most the one it was writing. */
static void killed(const char *path) {
    created(path);
    for (int turn = 0; turn < 12; turn++) {
        int told[2];
        REQUIRE(pipe(told) == 0);
        pid_t writer = fork();
        REQUIRE(writer >= 0);
        if (writer == 0) {
            uintptr_t memory = opened(path, 2, 0);
            int64_t kept = channel(memory, "told", 0, 1);
            for (;;) {
                write_number(memory, kept, 3 * now(memory));
                int64_t step = advanced(memory);
                if (write(told[1], &step, sizeof step) != sizeof step)
                    _exit(1);
            }
        }
        REQUIRE(close(told[1]) == 0);
        int64_t step = 0, heard = 0;
        for (int answers = 0; answers <= turn % 4; answers++)
            REQUIRE(read(told[0], &heard, sizeof heard) == sizeof heard);
        usleep((useconds_t)(turn * 700));
        REQUIRE(kill(writer, SIGKILL) == 0 && waitpid(writer, NULL, 0) == writer);
        while (read(told[0], &step, sizeof step) == sizeof step)
            heard = step;
        REQUIRE(close(told[0]) == 0);
        uintptr_t memory = opened(path, 2, 0);
        int64_t kept = channel(memory, "told", 0, 1);
        REQUIRE(now(memory) == heard || now(memory) == heard + 1);
        for (int64_t past = 0; past < now(memory); past++)
            REQUIRE(read_number(memory, kept, past) == 3 * past);
        elisa_agent_memory_close(memory);
    }
}

/* Where the disk takes no more, the step stays open and can be ended once there is room. */
static void crowded(const char *path) {
    static uint8_t large[100000];
    struct rlimit before, tight;
    int64_t step, size;
    created(path);
    uintptr_t memory = opened(path, -1, 0);
    int64_t kept = channel(memory, "large", 0, 1);
    write_number(memory, kept, 5);
    advanced(memory);
    memset(large, 3, sizeof large);
    ANSWERS(0, elisa_agent_memory_write(memory, kept, large, sizeof large, 0, NULL, 0));
    REQUIRE(signal(SIGXFSZ, SIG_IGN) != SIG_ERR && getrlimit(RLIMIT_FSIZE, &before) == 0);
    tight = before;
    tight.rlim_cur = 50000;
    REQUIRE(setrlimit(RLIMIT_FSIZE, &tight) == 0);
    REQUIRE(elisa_agent_memory_advance(memory, &step, 1) != 0);
    REQUIRE(now(memory) == 1);
    uintptr_t other = opened(path, -1, 0);
    REQUIRE(now(other) == 1 && read_number(other, channel(other, "large", 0, 1), 0) == 5);
    elisa_agent_memory_close(other);
    REQUIRE(setrlimit(RLIMIT_FSIZE, &before) == 0);
    REQUIRE(advanced(memory) == 2);
    elisa_agent_memory_close(memory);
    memory = opened(path, -1, 0);
    kept = channel(memory, "large", 0, 1);
    memset(large, 0, sizeof large);
    ANSWERS(0, elisa_agent_memory_at(memory, kept, 1, &size, 1, large, sizeof large));
    REQUIRE(size == sizeof large && large[0] == 3 && large[sizeof large - 1] == 3);
    elisa_agent_memory_close(memory);
}

static int64_t most_held(void) {
    struct rusage usage;
    REQUIRE(getrusage(RUSAGE_SELF, &usage) == 0);
#ifdef __APPLE__
    return usage.ru_maxrss;
#else
    return 1024 * (int64_t)usage.ru_maxrss;
#endif
}

/* However long a memory lives, its calls leave nothing behind. */
static void lasting(const char *path, uint32_t paged) {
    static uint8_t page[4096], data[4 * sizeof page];
    uintptr_t memory = opened(path, 2, 4);
    int64_t kept = channel(memory, "kept", 8, paged), held = 0, size, age, written[4], ends[4], counts[2];
    ANSWERS(0, elisa_agent_memory_ahead(memory, 2, 0.1, 1, 16, 8));
    for (int turn = 0; turn < 700; turn++) {
        ANSWERS(0, elisa_agent_memory_write(memory, kept, page, sizeof page, 1, BYTES("key")));
        ANSWERS(0, elisa_agent_memory_note(memory, BYTES("note"), page, sizeof page, turn % 3 + 1));
        int64_t step = advanced(memory);
        if (step > 6) {
            ANSWERS(0, elisa_agent_memory_at(memory, kept, step - 6, &size, 1, data, sizeof data));
            ANSWERS(0, elisa_agent_memory_recent(memory, kept, 4, written, 4, ends, 4, data, sizeof data, counts, 2));
        }
        int32_t recalled = elisa_agent_memory_recall(memory, BYTES("note"), &age, 1, &size, 1, data, sizeof data);
        REQUIRE(recalled == 0 || recalled == ABSENT);
        if (turn == 100)
            held = most_held();
    }
    /* A page left behind by each turn would come to three times this. */
    REQUIRE(most_held() - held < 800000);
    elisa_agent_memory_close(memory);
}

int main(int count, char **words) {
    char path[1024];
    uintptr_t memory;
    REQUIRE(count == 2);
    /* First, since a process never forgets the most memory it held. */
    lasting("", 0);
    REQUIRE(snprintf(path, sizeof path, "%s.lasting", words[1]) < (int)sizeof path);
    created(path);
    lasting(path, 1);
    ANSWERS(SHAPE, elisa_agent_memory_open("", -2, -1, 0, -1, &memory, 1));
    REQUIRE(snprintf(path, sizeof path, "%s.none", words[1]) < (int)sizeof path);
    ANSWERS(STORAGE, elisa_agent_memory_open(path, -1, -1, 0, -1, &memory, 1));

    memory = opened("", -1, 0);
    int64_t number;
    ANSWERS(SHAPE, elisa_agent_memory_channel(memory, BYTES("paged"), 1, 1, &number, 1));
    served(memory, 0);
    noted(memory);
    elisa_agent_memory_close(memory);

    created(words[1]);
    for (int64_t entries = -1; entries < 3; entries++) {
        REQUIRE(snprintf(path, sizeof path, "%s.%d", words[1], (int)entries + 1) < (int)sizeof path);
        created(path);
        memory = opened(path, entries, 4);
        served(memory, 1);
        noted(memory);
        uintptr_t second = opened(path, entries, 4);
        int64_t mine = channel(memory, "raced", 0, 1), yours = channel(second, "raced", 0, 1);
        write_number(memory, mine, 1);
        write_number(second, yours, 2);
        int64_t step = advanced(memory);
        ANSWERS(CONFLICT, elisa_agent_memory_advance(second, &number, 1));
        elisa_agent_memory_close(second);
        elisa_agent_memory_close(memory);
        memory = opened(path, entries, 0);
        REQUIRE(now(memory) == step && read_number(memory, channel(memory, "raced", 0, 1), step - 1) == 1);
        elisa_agent_memory_close(memory);
    }
    REQUIRE(snprintf(path, sizeof path, "%s.ruled", words[1]) < (int)sizeof path);
    created(path);
    ruled(path);
    stepped(path);
    REQUIRE(snprintf(path, sizeof path, "%s.ahead", words[1]) < (int)sizeof path);
    created(path);
    fetched_ahead(path);
    REQUIRE(snprintf(path, sizeof path, "%s.killed", words[1]) < (int)sizeof path);
    killed(path);
    REQUIRE(snprintf(path, sizeof path, "%s.crowded", words[1]) < (int)sizeof path);
    crowded(path);
    elisa_agent_memory_close(0);
    puts("memory: ok");
    return 0;
}
