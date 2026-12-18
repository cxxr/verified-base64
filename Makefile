CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
ARCH ?= $(shell uname -m | sed 's/arm64/aarch64/')
BUILD := build/$(ARCH)
ifeq ($(ARCH),x86_64)
  TARGET := $(if $(filter Darwin,$(shell uname)),-arch x86_64,)
  ASM := asm/x86_64.S
else ifeq ($(ARCH),armv7)
  # ARMv7-A NEON, A32, hard-float. Off an ARMv7 host, run under qemu-arm.
  CC := arm-linux-gnueabihf-gcc
  TARGET := -march=armv7-a -mfpu=neon -mfloat-abi=hard
  ASM := asm/armv7.S
  RUN ?= $(if $(filter armv7%,$(shell uname -m)),,qemu-arm -L /usr/arm-linux-gnueabihf)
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

ifeq ($(shell uname),Darwin)
  SHARED := $(BUILD)/libvb64.dylib
  SHARED_FLAGS := -dynamiclib -install_name @rpath/libvb64.dylib
else
  SHARED := $(BUILD)/libvb64.so
  SHARED_FLAGS := -shared -Wl,-soname,libvb64.so
endif

LIB_OBJS := $(BUILD)/asm.o $(BUILD)/dispatch.o

.PHONY: all shared test test-tsan test-assembly bench go-test sync-go check-go py-test proofs asm check-asm clean
all: $(BUILD)/libvb64.a
shared: $(SHARED)

$(BUILD)/asm.o: $(ASM) | $(BUILD)
	$(CC) $(TARGET) -c $< -o $@
$(BUILD)/dispatch.o: src/dispatch.c include/vb64.h | $(BUILD)
	$(CC) $(TARGET) $(CFLAGS) -fPIC -Iinclude -c $< -o $@
$(BUILD)/libvb64.a: $(LIB_OBJS)
	ar rcs $@ $^
$(SHARED): $(LIB_OBJS)
	$(CC) $(TARGET) $(SHARED_FLAGS) -o $@ $^
$(BUILD)/test: tests/test.c tests/ref.h $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ tests/test.c $(BUILD)/libvb64.a
$(BUILD)/bench: bench/bench.c $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -Itests -o $@ bench/bench.c $(BUILD)/libvb64.a
$(BUILD):
	mkdir -p $@

$(BUILD)/race: tests/race.c $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -pthread -Iinclude -o $@ $^
test: $(BUILD)/test $(BUILD)/race test-assembly
	$(RUN) $(BUILD)/race
	$(RUN) $(BUILD)/test
test-assembly:
	CC="$(CC)" sh tests/assembly.sh
# Instrument dispatch.c itself, including its first access to the cache.
test-tsan: $(BUILD)/asm.o
	$(CC) $(TARGET) $(CFLAGS) -g -fsanitize=thread -pthread -Iinclude \
	  -o $(BUILD)/race-tsan tests/race.c src/dispatch.c $<
	$(RUN) $(BUILD)/race-tsan
bench: $(BUILD)/bench
	$(RUN) $(BUILD)/bench
GOARCH_x86_64 := amd64
GOARCH_aarch64 := arm64
GOARCH_armv7 := arm
GOARCH_i686 := 386
go-test: check-go
	cd go && CGO_ENABLED=1 GOARCH=$(GOARCH_$(ARCH)) GOARM=7 CC="$(CC) $(TARGET)" \
	  go test -count=1 $(if $(RUN),-exec "$(RUN)") ./...

# Go compiles only the files inside its package, so go/ holds copies.
GO_COPIES := include/vb64.h:go/vb64.h src/dispatch.c:go/dispatch.c \
  asm/aarch64.S:go/vb64_arm64.S asm/x86_64.S:go/vb64_amd64.S \
  asm/armv7.S:go/vb64_arm.S asm/i686.S:go/vb64_386.S
sync-go:
	$(foreach p,$(GO_COPIES),cp $(subst :, ,$(p)) &&) true
check-go:
	@$(foreach p,$(GO_COPIES),cmp $(subst :, ,$(p)) &&) true || \
	  { echo "go/ has stale copies: run make sync-go" >&2; exit 1; }

# Builds the CPython extension in place (no setuptools needed) and runs its tests.
PYTHON ?= python3
PY_EXT := python/vb64/_vb64$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
PY_LINK := $(if $(filter Darwin,$(shell uname)),-bundle -undefined dynamic_lookup,-shared)
$(PY_EXT): python/vb64/_vb64.c include/vb64.h $(LIB_OBJS)
	$(CC) $(TARGET) $(CFLAGS) -fPIC $(PY_LINK) -Iinclude \
	  -I$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("INCLUDEPY"))') \
	  -o $@ python/vb64/_vb64.c $(LIB_OBJS)
py-test: $(PY_EXT)
	cd python && $(RUN) $(PYTHON) -m unittest discover -s tests -v

proofs:
	cd lean && lake build
asm:
	cd lean && lake build && lake exe emit ../asm
	$(MAKE) sync-go
# Fails if the checked-in assembly is not what the proven Lean programs print.
check-asm:
	cd lean && lake build && lake exe emit ../build/asm-check
	diff -r asm build/asm-check
clean:
	rm -rf build
