/* Looking ahead and teaching to a count of paid runs, through elisa_agent_searches.h alone. */
#include <stdint.h>
#include <string.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200, STOPPED = 202, DEEP = 20000 };

/* Places on a line. Action 0 steps on, action 1 leads nobody knows where, and action 2 is ruled out. The line ends. */
typedef struct {
    int64_t end, failing, places[DEEP + 1];
} Line;

static int64_t looked(void *context, int64_t question, int64_t level, int64_t action) {
    Line *line = context;
    if (line->places[level] == line->failing) return -1;
    if (question == 0) return action == 2;
    if (question == 2) return line->places[level] == line->end ? 0 : 1;
    if (action == 1) return 0;
    line->places[level + 1] = line->places[level] + 1;
    return 1;
}

static void looks(void) {
    static Line line;
    line.end = 5;
    line.failing = -1;
    int64_t actions[3], found;
#define FURTHEST(DEPTH, ROOM) elisa_agent_ahead_furthest(3, DEPTH, (uintptr_t)looked, (uintptr_t)&line, actions, ROOM, &found, 1)
    ANSWERS(0, FURTHEST(5, 3));
    REQUIRE(found == 2 && actions[0] == 0 && actions[1] == 1);
    ANSWERS(0, FURTHEST(6, 3));
    REQUIRE(found == 1 && actions[0] == 1);
    ANSWERS(0, FURTHEST(0, 3));
    REQUIRE(found == 3);
    ANSWERS(SHAPE, FURTHEST(5, 2));
    line.failing = 3;
    ANSWERS(STOPPED, FURTHEST(5, 3));
    line.end = DEEP;
    line.failing = -1;
    ANSWERS(0, FURTHEST(DEEP, 3));
    REQUIRE(found == 2);
}

typedef struct {
    int64_t runs, kept, ended, most;
} Pupil;

/* Every third run is not paid. A run has as many lessons as there were runs before it. */
static int64_t taught(void *context, int64_t question, int64_t lesson) {
    Pupil *pupil = context;
    if (question == 2) return pupil->ended++;
    if (question == 1) return lesson < pupil->runs && pupil->kept < pupil->most ? pupil->kept++ : -1;
    const int64_t lessons = pupil->runs++;
    return pupil->runs % 3 == 0 ? -1 - lessons : lessons;
}

static void lessons(void) {
    Pupil pupil = {.most = 100};
    int64_t counts[4];
#define TEACH(COUNT, LIMIT) elisa_agent_lessons_teach(COUNT, LIMIT, (uintptr_t)taught, (uintptr_t)&pupil, counts, 4)
    ANSWERS(0, TEACH(3, 10));
    REQUIRE(!memcmp(counts, (int64_t[]){4, 3, 4, 2}, sizeof counts) && pupil.kept == 4 && pupil.ended == 4);
    ANSWERS(0, TEACH(3, 3));
    REQUIRE(counts[0] == 3 && counts[1] == 2);
    ANSWERS(MALFORMED, TEACH(0, 3));
    ANSWERS(MALFORMED, TEACH(4, 3));
    pupil.most = pupil.kept;
    ANSWERS(STOPPED, TEACH(3, 3));
}

int main(void) {
    int64_t held = 0;
    for (int turn = 0; turn < 300; turn++) {
        looks();
        lessons();
        if (turn == 30) held = most_held();
    }
    REQUIRE(most_held() < held + held / 4);
    return 0;
}
