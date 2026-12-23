/* Reads a scene through elisa_agent.h alone: a block two by two, a value at one place and a floor that fills no box. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"

enum { SHAPE = 20, SMALL = 21, LARGE = 88, AXES = 2, SIDE = 5, CELLS = SIDE * SIDE, FLOOR = 0, BLOCK = 1, MARK = 2, UNSEEN = 3, KINDS = 4, ROW = 4 + AXES };

#define REQUIRE(condition)                                          \
    do {                                                            \
        if (!(condition)) {                                         \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
            exit(1);                                                \
        }                                                           \
    } while (0)

int main(void) {
    int64_t positions[CELLS * AXES], values[CELLS], corners[KINDS * AXES];
    uint8_t marks[KINDS];
    for (int cell = 0; cell < CELLS; cell++) {
        int row = cell / SIDE, column = cell % SIDE;
        positions[AXES * cell] = row - 1;
        positions[AXES * cell + 1] = column;
        values[cell] = row >= 1 && row <= 2 && column >= 2 && column <= 3 ? BLOCK : row == 4 && column == 0 ? MARK : FLOOR;
    }
    REQUIRE(elisa_agent_scene_anchors(AXES, positions, CELLS * AXES, values, CELLS, marks, KINDS, corners, KINDS * AXES) == 0);
    REQUIRE(!marks[FLOOR] && marks[BLOCK] && marks[MARK] && !marks[UNSEEN]);
    REQUIRE(corners[AXES * BLOCK] == 0 && corners[AXES * BLOCK + 1] == 2);
    REQUIRE(corners[AXES * MARK] == 3 && corners[AXES * MARK + 1] == 0);

    const int64_t probes[9 * ROW] = {
        0, 0, 0, 0, 0, 2,          /* the block, where it stands */
        0, 0, 0, 0, 9, 9,          /* outside the scene */
        1, MARK, 0, 0, -1, 0,      /* beside the mark: floor */
        1, BLOCK, 0, 0, 1, 1,      /* the block's far corner */
        1, BLOCK, 0, 0, -9, 0,     /* outside the scene */
        1, FLOOR, 0, 0, 0, 0,      /* the floor marks no place */
        2, BLOCK, MARK, 0, 0, 0,   /* the mark is ahead along the first axis */
        2, BLOCK, MARK, 1, 0, 0,   /* and behind along the second */
        2, BLOCK, UNSEEN, 0, 0, 0, /* nothing to look towards */
    };
    const int64_t expected[9] = {BLOCK + 1, 0, FLOOR + 1, BLOCK + 1, 0, 0, 3, 1, 0};
    int64_t codes[9];
    REQUIRE(elisa_agent_scene_read(AXES, positions, CELLS * AXES, values, CELLS, probes, 9 * ROW, codes, 9) == 0);
    for (int probe = 0; probe < 9; probe++) REQUIRE(codes[probe] == expected[probe]);

    REQUIRE(elisa_agent_scene_read(AXES, positions, CELLS * AXES, values, CELLS, probes, ROW - 1, codes, 1) == SHAPE);
    REQUIRE(elisa_agent_scene_read(AXES, positions, CELLS * AXES - 1, values, CELLS, probes, ROW, codes, 1) == SHAPE);
    REQUIRE(elisa_agent_scene_anchors(AXES, positions, CELLS * AXES, values, CELLS, marks, MARK, corners, MARK * AXES) == SHAPE);
    positions[0] = positions[AXES];
    positions[1] = positions[AXES + 1];
    REQUIRE(elisa_agent_scene_read(AXES, positions, CELLS * AXES, values, CELLS, probes, ROW, codes, 1) == SHAPE);

    /* Two values, one step around each: 8 offsets and 2 axes of the way to the other. Eight turns carry them over. */
    int64_t pool[20 * ROW], turns[8 * 20], size;
    REQUIRE(elisa_agent_scene_pool(2, 1, AXES, NULL, 0, &size, 1) == SMALL && size == 20 * ROW);
    REQUIRE(elisa_agent_scene_pool(2, 1, AXES, pool, 20 * ROW, &size, 1) == 0);
    REQUIRE(pool[0] == 1 && pool[4] == -1 && pool[5] == -1 && pool[16 * ROW] == 2 && pool[16 * ROW + 2] == 1);
    REQUIRE(elisa_agent_scene_turns(AXES, pool, 20 * ROW, turns, 8 * 20, &size, 1) == 0 && size == 8 * 20);
    for (int probe = 0; probe < 20; probe++) REQUIRE(turns[probe] == probe);
    for (int turn = 1; turn < 8; turn++) {
        int seen = 0;
        for (int probe = 0; probe < 20; probe++) seen |= 1 << turns[turn * 20 + probe];
        REQUIRE(seen == (1 << 20) - 1);
    }
    REQUIRE(elisa_agent_scene_turns(AXES, pool, ROW + 1, turns, 8 * 20, &size, 1) == SHAPE);
    REQUIRE(elisa_agent_scene_turns(7, pool, 11, turns, 8 * 20, &size, 1) == LARGE);
    REQUIRE(elisa_agent_scene_pool(2, INT64_MAX, AXES, NULL, 0, &size, 1) == LARGE);
    puts("a scene is read");
    return 0;
}
