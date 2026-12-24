/*
 * Loaded into a program before the C library, this writes to the file that WATCHED_FILES names, a line for each call that
 * decides what stands after a power cut:
 *
 *     kept PATH SIZE            the drive has the contents of the file, or the names in the folder, at PATH
 *     named EARLIER PATH        the file at EARLIER got the name PATH, by a rename or a link
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <unistd.h>

static void told(const char *line) {
    const char *path = getenv("WATCHED_FILES");
    FILE *stream = path ? fopen(path, "a") : NULL;
    if (stream) {
        fputs(line, stream);
        fclose(stream);
    }
}

static void named(const char *earlier, const char *path) {
    char line[2 * PATH_MAX + 16];
    snprintf(line, sizeof line, "named\t%s\t%s\n", earlier, path);
    told(line);
}

static void kept(int descriptor) {
    char path[PATH_MAX] = "", line[PATH_MAX + 48];
    struct stat status;
#ifdef __APPLE__
    if (fcntl(descriptor, F_GETPATH, path) != 0) return;
#else
    char link[64];
    snprintf(link, sizeof link, "/proc/self/fd/%d", descriptor);
    if (readlink(link, path, sizeof path - 1) < 0) return;
#endif
    if (fstat(descriptor, &status) != 0) return;
    snprintf(line, sizeof line, "kept\t%s\t%lld\n", path, S_ISDIR(status.st_mode) ? 0LL : (long long)status.st_size);
    told(line);
}

#ifdef __APPLE__
/* The loader leaves this library's own calls alone, so each reaches the C library. */
static int watched_fcntl(int descriptor, int command, ...) {
    va_list arguments;
    va_start(arguments, command);
    void *argument = va_arg(arguments, void *);
    va_end(arguments);
    int status = fcntl(descriptor, command, argument);
    if (status == 0 && command == F_FULLFSYNC) kept(descriptor);
    return status;
}

static int watched_rename(const char *earlier, const char *path) {
    int status = rename(earlier, path);
    if (status == 0) named(earlier, path);
    return status;
}

static int watched_link(const char *earlier, const char *path) {
    int status = link(earlier, path);
    if (status == 0) named(earlier, path);
    return status;
}

#define WATCHED(name) \
    __attribute__((used, section("__DATA,__interpose"))) static const struct { const void *ours, *theirs; } \
        name##_pair = {(const void *)watched_##name, (const void *)name}
WATCHED(fcntl);
WATCHED(rename);
WATCHED(link);
#else
int fsync(int descriptor) {
    int (*theirs)(int) = (int (*)(int))dlsym(RTLD_NEXT, "fsync");
    int status = theirs(descriptor);
    if (status == 0) kept(descriptor);
    return status;
}

int rename(const char *earlier, const char *path) {
    int (*theirs)(const char *, const char *) = (int (*)(const char *, const char *))dlsym(RTLD_NEXT, "rename");
    int status = theirs(earlier, path);
    if (status == 0) named(earlier, path);
    return status;
}

int link(const char *earlier, const char *path) {
    int (*theirs)(const char *, const char *) = (int (*)(const char *, const char *))dlsym(RTLD_NEXT, "link");
    int status = theirs(earlier, path);
    if (status == 0) named(earlier, path);
    return status;
}
#endif
