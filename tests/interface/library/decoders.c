/* Fitting a decoder to labelled data, through elisa_agent_searches.h alone. */
#include <stdint.h>

#include "elisa_agent.h"
#include "elisa_agent_searches.h"
#include "require.h"

enum { SHAPE = 20, MALFORMED = 200, COUNT = 8 };

int main(void) {
    /* Key 0 has label 1 twice and 0 once; key 1 has 2 and 0 once each, 2 first; key 2 has only 0; key 3 is not there. */
    const int64_t keys[] = {0, 1, 0, 0, 1, 2, 2, 2}, labels[] = {0, 2, 1, 1, 0, 0, 0, 1};
    int64_t places[4], fallback;
    REQUIRE(elisa_agent_decoders_fit(keys, COUNT, labels, COUNT, 3, places, 4, &fallback, 1) == 0);
    REQUIRE(places[0] == 2 && places[1] == 1 && places[2] == 5 && places[3] == -1 && fallback == 0);
    ANSWERS(MALFORMED, elisa_agent_decoders_fit(keys, COUNT, labels, COUNT, 2, places, 4, &fallback, 1));
    ANSWERS(MALFORMED, elisa_agent_decoders_fit(keys, COUNT, labels, COUNT, 3, places, 2, &fallback, 1));
    ANSWERS(MALFORMED, elisa_agent_decoders_fit(keys, COUNT, labels, COUNT - 1, 3, places, 4, &fallback, 1));
    ANSWERS(MALFORMED, elisa_agent_decoders_fit(NULL, 0, NULL, 0, 3, places, 4, &fallback, 1));
    ANSWERS(SHAPE, elisa_agent_decoders_fit(keys, COUNT, labels, COUNT, 3, places, 4, &fallback, 0));
    return 0;
}
