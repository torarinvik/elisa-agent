/* Reads a scene through elisa_agent.h alone: a block two by two, a value at one place and a floor that fills no box. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "elisa_agent.h"

enum { SHAPE = 20, AXES = 2, SIDE = 5, CELLS = SIDE * SIDE, FLOOR = 0, BLOCK = 1, MARK = 2, UNSEEN = 3, KINDS = 4, ROW = 4 + AXES };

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
    puts("a scene is read");
    return 0;
}
