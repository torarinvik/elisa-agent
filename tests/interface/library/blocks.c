/* Keeps blocks and vectors in folders: blocks LIBRARY PARTS KEYS, three empty folders. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "elisa_agent.h"
#include "elisa_agent_blocks.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 162, KNOWN = 164, UNKNOWN = 165, READ = 166, DAMAGED = 167, ROOM = 3, MANY = 40 };
#define NAME(text) (const uint8_t *)(text), strlen(text)

static void filled(uintptr_t blocks, const char *name, uint32_t fresh, char *path) {
    uint64_t size;
    ANSWERS(0, elisa_agent_blocks_path(blocks, NAME(name), fresh, (uint8_t *)path, 4096, &size, 1));
    REQUIRE(size == strlen(path) + 1);
}

/* Writes a file of one number, as a caller would write a block. */
static void written(uintptr_t blocks, const char *name, int value) {
    char path[4096];
    filled(blocks, name, 1, path);
    FILE *file = fopen(path, "wb");
    REQUIRE(file && fprintf(file, "%d", value) > 0 && fclose(file) == 0);
}

static int stored(uintptr_t blocks, const char *name) {
    char path[4096];
    int value;
    filled(blocks, name, 0, path);
    FILE *file = fopen(path, "rb");
    REQUIRE(file && fscanf(file, "%d", &value) == 1 && fclose(file) == 0);
    return value;
}

static void added(uintptr_t blocks, int value) {
    char name[32];
    snprintf(name, sizeof name, "block %d", value);
    written(blocks, name, value);
    ANSWERS(0, elisa_agent_blocks_add(blocks, NAME(name)));
}

static void library(const char *folder) {
    const char *reads = "block 3block 1";
    const int64_t ends[2] = {7, 14};
    int64_t asked[3], gone[ROOM], numbers[4], count, number;
    uint8_t text[32];
    uint64_t size;
    uintptr_t blocks, other;
    ANSWERS(SHAPE, elisa_agent_blocks_open(folder, 0, 1, &blocks, 1));
    ANSWERS(0, elisa_agent_blocks_open(folder, ROOM, 1, &blocks, 1));
    ANSWERS(0, elisa_agent_blocks_open(folder, ROOM, 1, &other, 1));
    for (int value = 0; value < 5; value++)
        added(value % 2 ? blocks : other, value);
    ANSWERS(KNOWN, elisa_agent_blocks_add(blocks, NAME("block 2")));
    ANSWERS(UNKNOWN, elisa_agent_blocks_ask(blocks, NAME("block 9"), asked, 3, gone, ROOM));
    for (int value = 0; value < 5; value++) {
        char name[32];
        snprintf(name, sizeof name, "block %d", value);
        ANSWERS(0, elisa_agent_blocks_ask(blocks, NAME(name), asked, 3, gone, ROOM));
        REQUIRE(asked[1] == 0 && asked[2] == (value >= ROOM) && stored(blocks, name) == value);
        ANSWERS(0, elisa_agent_blocks_ask(blocks, NAME(name), asked, 3, gone, ROOM));
        REQUIRE(asked[1] == 1 && asked[2] == 0);
    }
    ANSWERS(SHAPE, elisa_agent_blocks_register(blocks, NAME("expert"), NAME(reads), ends, 1));
    ANSWERS(0, elisa_agent_blocks_register(blocks, NAME("expert"), NAME(reads), ends, 2));
    ANSWERS(KNOWN, elisa_agent_blocks_register(other, NAME("expert"), NAME(reads), ends, 2));
    ANSWERS(READ, elisa_agent_blocks_remove(other, NAME("block 3"), &number, 1));
    ANSWERS(SMALL, elisa_agent_blocks_reading(blocks, NAME("expert"), numbers, 1, &count, 1));
    REQUIRE(count == 2);
    ANSWERS(0, elisa_agent_blocks_reading(blocks, NAME("expert"), numbers, 4, &count, 1));
    ANSWERS(0, elisa_agent_blocks_name(blocks, numbers[0], text, sizeof text, &size, 1));
    REQUIRE(size == 7 && memcmp(text, "block 3", 7) == 0);
    ANSWERS(0, elisa_agent_blocks_most_read(blocks, 4, numbers, 4, &count, 1));
    REQUIRE(count == 2);
    ANSWERS(0, elisa_agent_blocks_forget(other, NAME("expert")));
    ANSWERS(0, elisa_agent_blocks_remove(blocks, NAME("block 3"), &number, 1));
    ANSWERS(UNKNOWN, elisa_agent_blocks_remove(other, NAME("block 3"), &number, 1));
    elisa_agent_blocks_close(blocks);
    elisa_agent_blocks_close(other);

    /* A writer that is killed leaves blocks that can be read, and the next goes on. */
    for (int attempt = 0; attempt < 4; attempt++) {
        pid_t child = fork();
        REQUIRE(child >= 0);
        if (child == 0) {
            ANSWERS(0, elisa_agent_blocks_open(folder, ROOM, 1, &blocks, 1));
            for (int value = 0; value < MANY; value++)
                added(blocks, 100 * (attempt + 1) + value);
            _exit(0);
        }
        nanosleep(&(struct timespec){0, 60000000L * (attempt + 1)}, NULL);
        kill(child, SIGKILL);
        REQUIRE(waitpid(child, &(int){0}, 0) == child);
        ANSWERS(0, elisa_agent_blocks_open(folder, ROOM, 1, &blocks, 1));
        added(blocks, 1000 + attempt);
        for (number = 0; elisa_agent_blocks_name(blocks, number, text, sizeof text - 1, &size, 1) == 0; number++) {
            text[size] = 0;
            REQUIRE(stored(blocks, (char *)text) == atoi((char *)text + 6));
        }
        REQUIRE(number >= 5 + attempt);
        elisa_agent_blocks_close(blocks);
    }
}

static void parts(const char *folder) {
    int64_t asked[3], gone[ROOM];
    uintptr_t blocks;
    ANSWERS(0, elisa_agent_blocks_open(folder, 1, 0, &blocks, 1));
    ANSWERS(SHAPE, elisa_agent_blocks_add(blocks, NAME("part")));
    ANSWERS(UNKNOWN, elisa_agent_blocks_ask(blocks, NAME("part"), asked, 3, gone, ROOM));
    for (int value = 0; value < 3; value++) {
        written(blocks, "part", value);
        ANSWERS(0, elisa_agent_blocks_place(blocks, NAME("part")));
        ANSWERS(0, elisa_agent_blocks_keep(blocks, NAME("part"), asked, 3, gone, ROOM));
        REQUIRE(stored(blocks, "part") == value && asked[1] == (value > 0));
    }
    ANSWERS(0, elisa_agent_blocks_release(blocks, asked[0]));
    ANSWERS(0, elisa_agent_blocks_ask(blocks, NAME("part"), asked, 3, gone, ROOM));
    REQUIRE(asked[1] == 0);
    elisa_agent_blocks_close(blocks);
}

static void keys(const char *folder) {
    float key[2];
    int64_t places[3], count;
    uint64_t held;
    uint8_t text[8];
    uintptr_t opened;
    ANSWERS(0, elisa_agent_keys_open(folder, 2, &opened, 1));
    for (int row = 0; row < 9; row++) {
        char name[2] = {(char)('a' + row), 0};
        key[0] = (float)row;
        key[1] = 1;
        ANSWERS(SHAPE, elisa_agent_keys_add(opened, NAME(name), key, 1, &held, 1));
        ANSWERS(0, elisa_agent_keys_add(opened, NAME(name), key, 2, &held, 1));
    }
    elisa_agent_keys_close(opened);
    ANSWERS(0, elisa_agent_keys_open(folder, 2, &opened, 1));
    key[0] = 5.25f;
    ANSWERS(0, elisa_agent_keys_nearest(opened, key, 2, places, 3, &count, 1));
    REQUIRE(count == 3 && places[0] == 5 && places[1] == 6 && places[2] == 4);
    ANSWERS(0, elisa_agent_keys_name(opened, 5, text, sizeof text, &held, 1));
    REQUIRE(held == 1 && text[0] == 'f');
    elisa_agent_keys_close(opened);
}

int main(int argc, char **argv) {
    REQUIRE(argc == 4);
    library(argv[1]);
    parts(argv[2]);
    keys(argv[3]);
    puts("blocks: ok");
    return 0;
}
