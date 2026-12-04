# The reference runner of Boymoo, for the make of POSIX.1-2001.
# Run from the root of the repository:
#
#     make -f runner/Makefile
#
# It writes build/runner/boymoo-run.  CC, CFLAGS, LDFLAGS and OUT may be
# given on the command line, for example
#
#     make -f runner/Makefile CC=clang CFLAGS='-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wvla -O2'

.POSIX:

CC = c99
CFLAGS = -O1
LDFLAGS =
OUT = build/runner
GROUND = spec/ground.txt
SRC = runner/sys.c runner/heap.c runner/num.c runner/data.c runner/eval.c runner/events.c runner/prelude.c

all: $(OUT)/boymoo-run

$(OUT)/boymoo-run: $(SRC) runner/run.h runner/prelude.h $(OUT)/ground-data.h
	mkdir -p $(OUT)
	$(CC) $(CFLAGS) -I$(OUT) $(LDFLAGS) -o $(OUT)/boymoo-run $(SRC)

$(OUT)/ground-data.h: $(GROUND)
	mkdir -p $(OUT)
	od -A n -v -t u1 $(GROUND) | awk '{ for (i = 1; i <= NF; i++) printf "%s,", $$i; print "" } END { print "0" }' > $(OUT)/ground-data.h

clean:
	rm -f $(OUT)/boymoo-run $(OUT)/ground-data.h
