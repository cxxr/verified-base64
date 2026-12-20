CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
ARCH ?= $(shell uname -m | sed 's/^arm64$$/aarch64/; s/^amd64$$/x86_64/; s/^i[3-6]86$$/i686/; s/^armv7.*/armv7/')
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
else ifeq ($(ARCH),aarch64)
  TARGET := $(if $(filter Darwin,$(shell uname)),-arch arm64,)
  ASM := asm/aarch64.S
else
  $(error unknown ARCH $(ARCH): use aarch64, x86_64, armv7 or i686)
endif

# Decided by the compiler, so MinGW cross builds work from any host.
WINDOWS := $(if $(findstring mingw,$(shell $(CC) -dumpmachine))$(findstring windows,$(shell $(CC) -dumpmachine)),1)
BUILD := build/$(if $(WINDOWS),windows-)$(ARCH)
PIC := -fPIC
ifdef WINDOWS
  TARGET :=
  PIC :=
  EXE := .exe
  TEST_LDFLAGS := -static
  SHARED := $(BUILD)/vb64.dll
  IMPLIB := $(BUILD)/libvb64.dll.a
  SHARED_FLAGS := -shared -Wl,--out-implib,$(IMPLIB)
else ifeq ($(shell uname),Darwin)
  SHARED := $(BUILD)/libvb64.dylib
  SHARED_FLAGS := -dynamiclib -install_name @rpath/libvb64.dylib
else
  SHARED := $(BUILD)/libvb64.so
  SHARED_FLAGS := -shared -Wl,-soname,libvb64.so
endif

LIB_OBJS := $(BUILD)/asm.o $(BUILD)/dispatch.o

.PHONY: all shared dist test test-tsan test-assembly test-exports bench go-test sync-go check-go js-test sync-js check-js java java-test maven py-test proofs asm check-asm clean
all: $(BUILD)/libvb64.a
shared: $(SHARED)

# Header, license and both libraries for one platform, in one archive.
PLATFORM ?= $(if $(WINDOWS),windows,$(shell uname | tr A-Z a-z | sed 's/darwin/macos/'))-$(ARCH)
DIST := vb64-$(PLATFORM)
dist: $(BUILD)/libvb64.a $(SHARED)
	mkdir -p build/dist/$(DIST)
	cp include/vb64.h LICENSE $^ $(IMPLIB) build/dist/$(DIST)/
	tar -czf build/dist/$(DIST).tar.gz -C build/dist $(DIST)

$(BUILD)/asm.o: $(ASM) | $(BUILD)
	$(CC) $(TARGET) -c $< -o $@
$(BUILD)/dispatch.o: src/dispatch.c include/vb64.h | $(BUILD)
	$(CC) $(TARGET) $(CFLAGS) $(PIC) -Iinclude -c $< -o $@
$(BUILD)/libvb64.a: $(LIB_OBJS)
	$(AR) rcs $@ $^
$(SHARED): $(LIB_OBJS) $(if $(WINDOWS),src/vb64.def)
	$(CC) $(TARGET) $(SHARED_FLAGS) -o $@ $^
$(BUILD)/test$(EXE): tests/test.c tests/ref.h tests/regs.h $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ tests/test.c $(BUILD)/libvb64.a $(TEST_LDFLAGS)
$(BUILD)/bench$(EXE): bench/bench.c $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -Itests -o $@ bench/bench.c $(BUILD)/libvb64.a $(TEST_LDFLAGS)
$(BUILD):
	mkdir -p $@

$(BUILD)/race$(EXE): tests/race.c $(BUILD)/libvb64.a
	$(CC) $(TARGET) $(CFLAGS) -pthread -Iinclude -o $@ $^ $(TEST_LDFLAGS)
test: $(BUILD)/test$(EXE) $(BUILD)/race$(EXE) test-assembly test-exports
	$(RUN) $(BUILD)/race$(EXE)
	$(RUN) $(BUILD)/test$(EXE)
test-assembly:
	CC="$(CC)" sh tests/assembly.sh
test-exports: $(SHARED)
	sh tests/exports.sh $(SHARED)
# Instrument dispatch.c itself, including its first access to the cache.
test-tsan: $(BUILD)/asm.o
	$(CC) $(TARGET) $(CFLAGS) -g -fsanitize=thread -pthread -Iinclude \
	  -o $(BUILD)/race-tsan tests/race.c src/dispatch.c $<
	$(RUN) $(BUILD)/race-tsan
bench: $(BUILD)/bench$(EXE)
	$(RUN) $(BUILD)/bench$(EXE)
GOARCH_x86_64 := amd64
GOARCH_aarch64 := arm64
GOARCH_armv7 := arm
GOARCH_i686 := 386
go-test: check-go
	cd go && $(if $(WINDOWS),GOOS=windows )CGO_ENABLED=1 GOARCH=$(GOARCH_$(ARCH)) GOARM=7 CC="$(CC) $(TARGET)" \
	  go test -count=1 $(if $(RUN),-exec "$(RUN)") ./...

# Go and npm take only the files inside their package, so go/ and js/ hold copies.
GO_COPIES := include/vb64.h:go/vb64.h src/dispatch.c:go/dispatch.c \
  asm/aarch64.S:go/vb64_arm64.S asm/x86_64.S:go/vb64_amd64.S \
  asm/armv7.S:go/vb64_arm.S asm/i686.S:go/vb64_386.S LICENSE:go/LICENSE
JS_COPIES := asm/wasm.ts:js/src/wasm.ts LICENSE:js/LICENSE
sync-go:
	$(foreach p,$(GO_COPIES),cp $(subst :, ,$(p)) &&) true
sync-js:
	$(foreach p,$(JS_COPIES),cp $(subst :, ,$(p)) &&) true
check-go:
	@$(foreach p,$(GO_COPIES),cmp $(subst :, ,$(p)) &&) true || \
	  { echo "go/ has stale copies: run make sync-go" >&2; exit 1; }
check-js:
	@$(foreach p,$(JS_COPIES),cmp $(subst :, ,$(p)) &&) true || \
	  { echo "js/ has a stale copy: run make sync-js" >&2; exit 1; }

# Node runs the TypeScript sources directly, so this needs no build or packages.
js-test: check-js
	cd js && node --test

# The jar holds the class files and one native library per platform. JAVA_NATIVE
# is a folder of <platform>/<library>, by default with this platform only.
JAVA_OUT := build/java
JAVA_NATIVE ?= $(BUILD)/java-native
JAVA_LIB := me/seancassidy/vb64/native
JAR := $(JAVA_OUT)/verified-base64.jar
PATH_SEP := $(if $(WINDOWS),;,:)
$(BUILD)/java-native: $(SHARED)
	mkdir -p $@/$(PLATFORM)
	cp $(SHARED) $@/$(PLATFORM)/
java: $(JAVA_NATIVE)
	mkdir -p $(JAVA_OUT)/main/$(JAVA_LIB)
	javac --release 22 -Xlint:all,-restricted,-module -Werror -d $(JAVA_OUT)/main $(shell find java/src/main -name '*.java')
	cp -R $(JAVA_NATIVE)/. $(JAVA_OUT)/main/$(JAVA_LIB)/
	cp LICENSE $(JAVA_OUT)/main/
	jar --create --file $(JAR) -C $(JAVA_OUT)/main .
java-test: java
	javac --release 22 -Xlint:all -Werror -cp $(JAR) -d $(JAVA_OUT)/test $(shell find java/src/test -name '*.java')
	java --enable-native-access=ALL-UNNAMED -cp "$(JAR)$(PATH_SEP)$(JAVA_OUT)/test" me.seancassidy.vb64.VerifiedBase64Test

# The files that Maven Central takes, unsigned, in one archive for java/sign.sh.
# Set MAVEN_JAR to package a jar that is already built.
VERSION := $(shell sed -n 's/^version = "\(.*\)"/\1/p' pyproject.toml)
MAVEN := build/maven/me/seancassidy/verified-base64/$(VERSION)/verified-base64-$(VERSION)
MAVEN_JAR ?= $(JAR)
maven: $(if $(filter $(JAR),$(MAVEN_JAR)),java)
	rm -rf build/maven $(JAVA_OUT)/javadoc
	mkdir -p $(dir $(MAVEN)) $(JAVA_OUT)
	cp $(MAVEN_JAR) $(MAVEN).jar
	sed 's/@VERSION@/$(VERSION)/' java/pom.template.xml > $(MAVEN).pom
	jar --create --file $(MAVEN)-sources.jar -C java/src/main/java . -C . LICENSE
	javadoc -quiet -Werror -Xdoclint:all,-missing --release 22 -d $(JAVA_OUT)/javadoc \
	  -windowtitle verified-base64 $(shell find java/src/main -name '*.java')
	jar --create --file $(MAVEN)-javadoc.jar -C $(JAVA_OUT)/javadoc .
	tar -czf $(JAVA_OUT)/verified-base64-$(VERSION)-maven-unsigned.tar.gz -C build/maven me

# Builds the CPython extension without setuptools and runs its tests.
PYTHON ?= python3
PY_PACKAGE := $(BUILD)/python/vb64
PY_EXT := $(PY_PACKAGE)/_vb64$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
PY_LINK := $(if $(filter Darwin,$(shell uname)),-bundle -undefined dynamic_lookup,-shared)
$(PY_EXT): python/vb64/_vb64.c include/vb64.h $(LIB_OBJS)
	mkdir -p $(PY_PACKAGE)
	$(CC) $(TARGET) $(CFLAGS) -fPIC $(PY_LINK) -Iinclude \
	  -I$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("INCLUDEPY"))') \
	  -o $@ python/vb64/_vb64.c $(LIB_OBJS)
py-test: $(PY_EXT)
	cp python/vb64/__init__.py $(PY_PACKAGE)/
	PYTHONPATH=$(BUILD)/python $(RUN) $(PYTHON) -m unittest discover -s python/tests -v

proofs:
	cd lean && lake build
asm:
	cd lean && lake build && lake exe emit ../asm
	$(MAKE) sync-go sync-js
# Fails if the checked-in assembly is not what the proven Lean programs print.
check-asm:
	cd lean && lake build && lake exe emit ../build/asm-check
	diff -r asm build/asm-check
clean:
	rm -rf build
