CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
ARCH ?= $(shell uname -m | sed 's/arm64/aarch64/')
BUILD := build/$(ARCH)
ifeq ($(ARCH),x86_64)
  TARGET := $(if $(filter Darwin,$(shell uname)),-arch x86_64,)
  ASM := asm/x86_64.S
else ifeq ($(ARCH),i686)
  # Cross build for 32-bit x86 Linux; run the tests with qemu-i386 (or natively).
  CC := i686-linux-gnu-gcc
  TARGET :=
  ASM := asm/i686.S
  RUN ?= $(if $(filter i686 i386,$(shell uname -m)),,qemu-i386 -L /usr/i686-linux-gnu)
else
  TARGET := $(if $(filter Darwin,$(shell uname)),-arch arm64,)
  ASM := asm/aarch64.S
endif

LIB_OBJS := $(BUILD)/asm.o $(BUILD)/dispatch.o

.PHONY: all test bench proofs asm check-asm clean
all: $(BUILD)/libvb64.a

$(BUILD)/asm.o: $(ASM) | $(BUILD)
	$(CC) $(TARGET) -c $< -o $@
$(BUILD)/dispatch.o: src/dispatch.c include/vb64.h | $(BUILD)
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -c $< -o $@
$(BUILD)/libvb64.a: $(LIB_OBJS)
	ar rcs $@ $^
$(BUILD)/test: tests/test.c tests/ref.h $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ tests/test.c $(BUILD)/libvb64.a
$(BUILD)/bench: bench/bench.c $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -Itests -o $@ bench/bench.c $(BUILD)/libvb64.a
$(BUILD):
	mkdir -p $@

test: $(BUILD)/test
	$(RUN) $(BUILD)/test
bench: $(BUILD)/bench
	$(RUN) $(BUILD)/bench

proofs:
	cd lean && lake build
asm:
	cd lean && lake build && lake exe emit ../asm
# Fails if the checked-in assembly is not what the proven Lean programs print.
check-asm:
	cd lean && lake build && lake exe emit ../build/asm-check
	diff -r asm build/asm-check
clean:
	rm -rf build
