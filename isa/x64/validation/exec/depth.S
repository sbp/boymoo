#include "rosetta.S"

#define X64_DEPTH(name, kind, width, profile, arg, setup, ...) \
  X64_CASE(name, 0, setup, __VA_ARGS__)
#define X64_DEPTH_BRANCH(name, kind, width, profile, arg, setup, ...) \
  X64_BRANCH(name, 0, setup, __VA_ARGS__)
#define X64_DEPTH_SHORT(name, kind, width, profile, arg, setup, ...) \
  X64_SHORT_BRANCH(name, 0, setup, __VA_ARGS__)

Ldepth_rip_origin:
#include "depth-cases.h"
