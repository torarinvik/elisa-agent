/* Finds, checks and runs an installed expert through elisa_agent.h alone: packages FOLDER, as package.sh writes it. */
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elisa_agent.h"

enum { REFERENCE = 71, SHAPE = 20, FULL = 21, FOLDER = 60, FILES = 61, DIGEST = 62, MISSING = 65, LISTING = 67, KIND = 68, MANIFEST = 70, UNSIGNED = 71,
       SMALL = 162, UNKNOWN = 174, DIFFER = 175 };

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
#define BYTES(text) (const uint8_t *)(text), sizeof(text) - 1

typedef int64_t (*step)(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, double *);

static int32_t listed(const char *folder, char *texts, size_t room, int64_t *rows, uint64_t *counts) {
    return elisa_agent_packages_list((const uint8_t *)folder, strlen(folder) + 1, (uint8_t *)texts, room, rows, 5, counts, 3);
}

/* Calls again after changing one byte of a file, which is then put back. */
static void damaged(const char *path, const char *folder, int32_t expected) {
    char texts[256];
    int64_t rows[5];
    uint64_t counts[3];
    FILE *file = fopen(path, "r+b");
    REQUIRE(file != NULL);
    int first = fgetc(file);
    REQUIRE(fseek(file, 0, SEEK_SET) == 0 && fputc(first ^ 1, file) != EOF && fflush(file) == 0);
    ANSWERS(expected, listed(folder, texts, sizeof texts, rows, counts));
    REQUIRE(fseek(file, 0, SEEK_SET) == 0 && fputc(first, file) != EOF && fclose(file) == 0);
    ANSWERS(0, listed(folder, texts, sizeof texts, rows, counts));
}

/* What issuers say of an expert, in the claims that package.sh writes. */
static void evaluated(const char *folder, const uint8_t *expert) {
#define BENCHMARK BYTES("example.benchmark")
    char store[1024];
    uint8_t outcomes[4];
    uint64_t size;
    uint32_t held[2];
    snprintf(store, sizeof store, "%s/store", folder);
    ANSWERS(0, elisa_agent_evidence_outcomes(store, expert, REFERENCE, BENCHMARK, BYTES("examiner\0agreeing\0"), 0, outcomes, 4, &size, 1));
    REQUIRE(size == 4 && memcmp(outcomes, "\1\1\0\1", 4) == 0);
    ANSWERS(SMALL, elisa_agent_evidence_outcomes(store, expert, REFERENCE, BENCHMARK, BYTES("examiner\0"), 0, outcomes, 3, &size, 1));
    ANSWERS(DIFFER, elisa_agent_evidence_outcomes(store, expert, REFERENCE, BENCHMARK, BYTES("examiner\0rival\0"), 0, outcomes, 4, &size, 1));
    ANSWERS(UNKNOWN, elisa_agent_evidence_outcomes(store, expert, REFERENCE, BYTES("another"), BYTES("examiner\0"), 0, outcomes, 4, &size, 1));
    ANSWERS(UNKNOWN, elisa_agent_evidence_outcomes(store, expert, REFERENCE, BENCHMARK, BYTES("examiner\0"), 1, outcomes, 4, &size, 1));
    ANSWERS(SHAPE, elisa_agent_evidence_outcomes(store, expert, REFERENCE, BENCHMARK, BYTES("examiner"), 0, outcomes, 4, &size, 1));
    ANSWERS(0, elisa_agent_evidence_attested(store, expert, REFERENCE, BYTES("examiner\0"), 0, held, 2));
    REQUIRE(held[0] == 0 && held[1] == 1);
    ANSWERS(0, elisa_agent_evidence_attested(store, expert, REFERENCE, BYTES("prover\0"), 0, held, 2));
    REQUIRE(held[0] == 1 && held[1] == 0);
}

int main(int count, char **arguments) {
    REQUIRE(count == 2);
    const char *folder = arguments[1];
    char texts[256], path[1024], changed[1024];
    uint8_t data[1024], package[REFERENCE], experts[2 * REFERENCE], claim[REFERENCE];
    int64_t rows[5];
    uint64_t counts[3], size, ends[4];

    ANSWERS(0, listed(folder, texts, sizeof texts, rows, counts));
    REQUIRE(counts[0] == 1 && counts[1] == 7 + 0 + 1 + REFERENCE && counts[2] == 12);
    REQUIRE(rows[0] == 0 && rows[1] == 7 && rows[2] == 7 && rows[3] == 8 && rows[4] == 8 + REFERENCE);
    REQUIRE(memcmp(texts, "example1sha256:", 15) == 0);
    memcpy(package, texts + 8, REFERENCE);
    ANSWERS(FULL, listed(folder, texts, 8, rows, counts));
    REQUIRE(counts[1] == 8 + REFERENCE);
    ANSWERS(FOLDER, elisa_agent_packages_list(BYTES("no nought"), (uint8_t *)texts, sizeof texts, rows, 5, counts, 3));
    ANSWERS(FILES, listed("/nowhere", texts, sizeof texts, rows, counts));
    /* The same folder twice names its package twice. */
    int length = snprintf(path, sizeof path, "%s%c%s", folder, 0, folder);
    ANSWERS(LISTING, elisa_agent_packages_list((const uint8_t *)path, (size_t)length + 1, (uint8_t *)texts, sizeof texts, rows, 5, counts, 3));

    ANSWERS(0, elisa_agent_package_experts(folder, package, REFERENCE, experts, sizeof experts, &size, 1));
    REQUIRE(size == sizeof experts);
    ANSWERS(SHAPE, elisa_agent_package_experts(folder, package, REFERENCE, experts, sizeof experts, &size, 0));
    evaluated(folder, experts);
    ANSWERS(0, elisa_agent_package_object(folder, experts, REFERENCE, data, sizeof data, &size, 1));
    REQUIRE(size > 0 && memcmp(data, "{\"arguments\":", 13) == 0);
    ANSWERS(MISSING, elisa_agent_package_object(folder, BYTES("sha256:../../agent.lock"), data, sizeof data, &size, 1));

    ANSWERS(0, elisa_agent_package_library(folder, experts, REFERENCE, (uint8_t *)path, sizeof path, &size, 1));
    REQUIRE(path[size - 1] == 0);
    void *library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    REQUIRE(library != NULL);
    step run = (step)(uintptr_t)dlsym(library, "nca_step_v1");
    double confidence = 0.0;
    REQUIRE(run != NULL && run(BYTES("seven"), NULL, 0, data, sizeof data, &confidence) == 1);
    REQUIRE(data[0] == 's' && confidence == 1.0);
    REQUIRE(dlclose(library) == 0);
    ANSWERS(MANIFEST, elisa_agent_package_library(folder, experts + REFERENCE, REFERENCE, (uint8_t *)path, sizeof path, &size, 1));
    ANSWERS(KIND, elisa_agent_package_library(folder, package, REFERENCE, (uint8_t *)path, sizeof path, &size, 1));

    ANSWERS(0, elisa_agent_package_claims(folder, package, REFERENCE, claim, sizeof claim, &size, 1));
    REQUIRE(size == sizeof claim);
    ANSWERS(UNSIGNED, elisa_agent_package_claim_signed(folder, claim, REFERENCE, BYTES("scheme:0afe\0"), data, sizeof data, ends, 4));
    ANSWERS(UNSIGNED, elisa_agent_package_claim_signed(folder, claim, REFERENCE, NULL, 0, data, sizeof data, ends, 4));
    ANSWERS(KIND, elisa_agent_package_claim_signed(folder, package, REFERENCE, BYTES("scheme:0aff\0"), data, sizeof data, ends, 4));
    ANSWERS(0, elisa_agent_package_claim_signed(folder, claim, REFERENCE, BYTES("else\0scheme:0aff\0"), data, sizeof data, ends, 4));
    REQUIRE(ends[0] == 6 && ends[1] == 8 && ends[3] == ends[2] + 2);
    REQUIRE(memcmp(data, "scheme\x0a\xff{\"claim\":{\"wrong\":0.25},\"claim_kind\":\"audit\",\"issuer\":\"scheme:0aff\",\"kind\":\"attestation\",\"subject\":\"sha256:", 113) == 0);
    REQUIRE(memcmp(data + ends[2] - 2, "\"}\x01\x02", 4) == 0);
    /* The claims that package.sh signs with a key of RFC 8032: the library checks the signature itself. */
#define SIGNER BYTES("ed25519:fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025\0")
    ANSWERS(0, elisa_agent_package_claim_signed(folder, BYTES("sha256:e1e668ae67a14b0470db5680aeda38595f8a860fa07fbba5a4cb27bf9d08b8bd"), SIGNER, data, sizeof data, ends, 4));
    REQUIRE(ends[0] == 7 && ends[1] == 7 + 32 && ends[3] == ends[2] + 64);
    ANSWERS(UNSIGNED, elisa_agent_package_claim_signed(folder, BYTES("sha256:268feff9dab0afc8277cfc5a9129a709e55eb597788ad4b25a77f9f54de2def7"), SIGNER, data, sizeof data, ends, 4));

    snprintf(changed, sizeof changed, "%s/store/%.64s.json", folder, (const char *)experts + 7);
    damaged(changed, folder, DIGEST);
    snprintf(changed, sizeof changed, "%s/agent.lock", folder);
    damaged(changed, folder, LISTING);
    /* A library that was changed is refused before it is opened. */
    ANSWERS(0, elisa_agent_package_library(folder, experts, REFERENCE, (uint8_t *)path, sizeof path, &size, 1));
    FILE *file = fopen(path, "ab");
    REQUIRE(file != NULL && fputc(0, file) != EOF && fclose(file) == 0);
    ANSWERS(DIGEST, elisa_agent_package_library(folder, experts, REFERENCE, (uint8_t *)path, sizeof path, &size, 1));
    REQUIRE(remove(path) == 0);
    ANSWERS(FILES, elisa_agent_package_library(folder, experts, REFERENCE, (uint8_t *)path, sizeof path, &size, 1));
    return 0;
}
