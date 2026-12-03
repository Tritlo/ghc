#define _GNU_SOURCE
#include "Rts.h"
#include "GetTime.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>

static pthread_barrier_t start;

static void *read_cpu_times(void *unused)
{
    (void)unused;
    int result = pthread_barrier_wait(&start);
    assert(result == 0 || result == PTHREAD_BARRIER_SERIAL_THREAD);
    for (int i = 0; i < 1000; ++i) {
        assert(getCurrentThreadCPUTime() >= 0);
        assert(getProcessCPUTime() >= 0);
    }
    return NULL;
}

int main(void)
{
    pthread_t left, right;
    assert(pthread_barrier_init(&start, NULL, 3) == 0);
    assert(pthread_create(&left, NULL, read_cpu_times, NULL) == 0);
    assert(pthread_create(&right, NULL, read_cpu_times, NULL) == 0);
    int result = pthread_barrier_wait(&start);
    assert(result == 0 || result == PTHREAD_BARRIER_SERIAL_THREAD);
    assert(pthread_join(left, NULL) == 0);
    assert(pthread_join(right, NULL) == 0);
    assert(pthread_barrier_destroy(&start) == 0);
    puts("process CPU times passed");
    return 0;
}
