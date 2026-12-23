/* Looking at scenes within a budget, through elisa_agent_searches.h alone. */
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, SMALL = 87, MALFORMED = 200, STOPPED = 202, SIDE = 32, BLOCK = 0, GROUND = 1 };

/* A plain square with a three-by-three block at its corner; the block is numbered when it is first seen. */
typedef struct {
    int64_t left, top, numbers[2], met;
    int looks, most;
} Scene;

static int64_t look(void *context, const int64_t *position, size_t axes) {
    Scene *scene = context;
    REQUIRE(axes == 2);
    if (++scene->looks > scene->most) return -5;
    const int64_t x = position[0], y = position[1];
    if (x < 0 || y < 0 || x >= SIDE || y >= SIDE) return -1;
    const int kind = x >= scene->left && x < scene->left + 3 && y >= scene->top && y < scene->top + 3 ? BLOCK : GROUND;
    if (scene->numbers[kind] < 0) scene->numbers[kind] = scene->met++;
    return scene->numbers[kind];
}

static uintptr_t opened(void) {
    int64_t shape[] = {SIDE, SIDE}, order[SIDE * SIDE];
    uintptr_t gaze;
    for (int place = 0; place < SIDE * SIDE; place++) order[place] = place * 389 % (SIDE * SIDE);
    REQUIRE(elisa_agent_gaze_open(shape, 2, order, SIDE * SIDE, 5, &gaze, 1) == 0);
    return gaze;
}

/* The next frame, for which the one before is given back. */
static uintptr_t next(uintptr_t gaze, uintptr_t last, Scene *scene, int64_t budget, int64_t reserve, double idle) {
    uintptr_t frame;
    REQUIRE(elisa_agent_gaze_frame(gaze, last, (uintptr_t)look, (uintptr_t)scene, budget, reserve, idle, &frame, 1) == 0);
    elisa_agent_gaze_frame_close(last);
    return frame;
}

/* A block that goes to and fro is found with a few looks. */
static void following(void) {
    Scene scene = {.left = 4, .top = 20, .numbers = {-1, -1}, .most = 1 << 30};
    uintptr_t gaze = opened(), frame = 0;
    int64_t looks, corner[2], rows[8];
    uint32_t found;
    size_t count;
    for (int number = 0; number < 20000; number++) {
        scene.left = 4 + 2 * (number % 16 < 8 ? number % 16 : 16 - number % 16);
        frame = next(gaze, frame, &scene, 200, 10, 0);
        REQUIRE(elisa_agent_gaze_looks(frame, &looks, 1) == 0 && looks <= (number < 20 ? 190 : 20));
        REQUIRE(elisa_agent_gaze_where(frame, scene.numbers[BLOCK], corner, 2, &found, 1) == 0);
        REQUIRE(number < 20 || (found && corner[0] == scene.left && corner[1] == scene.top));
    }
    ANSWERS(SMALL, elisa_agent_gaze_read(frame, 3, rows, 1, &count, 1));
    /* The scatter meets the ground at its corner first, so it had a side before it was given up. */
    REQUIRE(count == 4 && elisa_agent_gaze_read(frame, 3, rows, 8, &count, 1) == 0);
    REQUIRE(rows[2] == scene.numbers[BLOCK] && rows[3] == 3);
    REQUIRE(elisa_agent_gaze_read(frame, 5, rows, 8, &count, 1) == 0 && count == 1 && rows[0] == scene.numbers[GROUND]);
    REQUIRE(elisa_agent_gaze_where(frame, scene.numbers[GROUND], corner, 2, &found, 1) == 0 && !found);
    elisa_agent_gaze_frame_close(frame);
    elisa_agent_gaze_close(gaze);
}

/* The caller's own readings take the looks kept for them, and no more; a position read twice takes one. */
static void reading(void) {
    Scene scene = {.left = 4, .top = 4, .numbers = {-1, -1}, .most = 1 << 30};
    uintptr_t gaze = opened(), frame = next(gaze, 0, &scene, 200, 150, 0.1);
    int64_t looks, value;
    REQUIRE(elisa_agent_gaze_looks(frame, &looks, 1) == 0 && looks <= 50);
    int spent = 0;
    for (int64_t y = 0; y < 200; y++) {
        for (int again = 0; again < 2; again++) {
            const int64_t position[] = {-9, y};
            REQUIRE(elisa_agent_gaze_get(frame, position, 2, 200, (uintptr_t)look, (uintptr_t)&scene, &value, 1) == 0);
            REQUIRE(value == -1 || value == -2);
            spent += value == -2;
        }
    }
    REQUIRE(scene.looks == 200 && spent == 2 * looks);
    REQUIRE(elisa_agent_gaze_looks(frame, &looks, 1) == 0 && looks == 200);
    elisa_agent_gaze_frame_close(frame);
    elisa_agent_gaze_close(gaze);
}

/* A look that fails ends its frame, and the gaze goes on from the one before. */
static void refusals(void) {
    Scene scene = {.left = 4, .top = 4, .numbers = {-1, -1}, .most = 1 << 30};
    uintptr_t gaze = opened(), frame = 0, none;
    int64_t looks, shape[] = {2, 2}, order[] = {0, 1, 2, 4}, position[] = {0, 0}, value;
    for (int number = 0; number < 30; number++) frame = next(gaze, frame, &scene, 200, 0, 0);
    scene.most = scene.looks + 2;
    ANSWERS(STOPPED, elisa_agent_gaze_frame(gaze, frame, (uintptr_t)look, (uintptr_t)&scene, 200, 0, 0, &none, 1));
    scene.most = 1 << 30;
    frame = next(gaze, frame, &scene, 200, 0, 0);
    REQUIRE(elisa_agent_gaze_looks(frame, &looks, 1) == 0 && looks == 3);
    ANSWERS(MALFORMED, elisa_agent_gaze_frame(gaze, frame, (uintptr_t)look, (uintptr_t)&scene, -1, 0, 0, &none, 1));
    ANSWERS(MALFORMED, elisa_agent_gaze_frame(gaze, frame, (uintptr_t)look, (uintptr_t)&scene, 9, 0, 1.5, &none, 1));
    ANSWERS(SHAPE, elisa_agent_gaze_get(frame, position, 1, 200, (uintptr_t)look, (uintptr_t)&scene, &value, 1));
    ANSWERS(MALFORMED, elisa_agent_gaze_open(shape, 2, order, 4, 5, &none, 1));
    ANSWERS(MALFORMED, elisa_agent_gaze_open(shape, 2, order, 3, 5, &none, 1));
    elisa_agent_gaze_frame_close(frame);
    elisa_agent_gaze_close(gaze);
}

int main(void) {
    following();
    reading();
    refusals();
    return 0;
}
