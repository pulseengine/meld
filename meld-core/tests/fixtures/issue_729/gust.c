typedef unsigned int u32;
typedef unsigned long long u64;
__attribute__((import_module("gust:hal/clock@0.1.1"), import_name("now-ticks"))) u64 now_ticks(void);
__attribute__((import_module("gust:hal/clock@0.1.1"), import_name("ticks-per-second"))) u64 ticks_per_second(void);
__attribute__((import_module("gust:hal/log@0.1.1"), import_name("write-bytes"))) u32 write_bytes(const char *p, u32 len);
__attribute__((import_module("gust:os/taskdisp@0.1.0"), import_name("poll-task"))) void poll_task(void);
static const char msg[] = "hello from gust";
static char buf[64];
__attribute__((export_name("run"))) u32 run(void) {
  poll_task();
  u64 t = now_ticks() / ticks_per_second();
  buf[0] = (char)t;
  for (int i = 0; i < 15; i++) buf[i + 1] = msg[i];
  return write_bytes(buf + 1, 15);
}
