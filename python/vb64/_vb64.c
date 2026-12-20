/* CPython bindings for the verified base64 routines (trusted, not proven). */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include "vb64.h"

/* Only release the GIL for immutable storage. Even a read-only memoryview
   might have a writable alias. Native writers need external synchronization. */
#define NOGIL_THRESHOLD (64 * 1024)

typedef struct {
  PyObject *error;
} module_state;

static module_state *get_state(PyObject *module) {
  return (module_state *)PyModule_GetState(module);
}

/* Takes a str too if str_error is given, and raises that if it is not ASCII. */
static int get_source(PyObject *obj, Py_buffer *view, PyObject *str_error) {
  if (str_error != NULL && PyUnicode_Check(obj)) {
    if (!PyUnicode_IS_ASCII(obj)) {
      PyErr_SetString(str_error,
                      "string argument should contain only ASCII characters");
      return -1;
    }
    view->obj = NULL;
    view->buf = (void *)PyUnicode_DATA(obj);
    view->len = PyUnicode_GET_LENGTH(obj);
    return 0;
  }
  return PyObject_GetBuffer(obj, view, PyBUF_SIMPLE);
}

static void release_source(Py_buffer *view) {
  if (view->obj != NULL) PyBuffer_Release(view);
}

typedef struct {
  size_t (*encoded_len)(size_t);
  size_t (*encode)(uint8_t *, const uint8_t *, size_t);
  size_t (*decode_capacity)(size_t);
  ptrdiff_t (*decode)(uint8_t *, const uint8_t *, size_t);
  const char *invalid;
} codec;

static size_t std_decode_capacity(size_t n) { return VB64_DECODE_CAPACITY(n); }
static const codec std_codec = {vb64_encoded_len, vb64_encode, std_decode_capacity,
                                vb64_decode, "invalid base64 input"};
static const codec url_codec = {vb64url_encoded_len, vb64url_encode, vb64url_decoded_len,
                                vb64url_decode, "invalid base64url input"};

static PyObject *encode_with(const codec *c, PyObject *arg) {
  Py_buffer src;
  if (get_source(arg, &src, NULL) < 0) return NULL;
  size_t n = (size_t)src.len;
  if (n > (size_t)(PY_SSIZE_T_MAX / 4) * 3) {
    release_source(&src);
    return PyErr_NoMemory();
  }
  PyObject *out = PyBytes_FromStringAndSize(NULL, (Py_ssize_t)c->encoded_len(n));
  if (out == NULL) {
    release_source(&src);
    return NULL;
  }
  uint8_t *dst = (uint8_t *)PyBytes_AS_STRING(out);
  if (n >= NOGIL_THRESHOLD && PyBytes_CheckExact(arg)) {
    Py_BEGIN_ALLOW_THREADS
    c->encode(dst, src.buf, n);
    Py_END_ALLOW_THREADS
  } else {
    c->encode(dst, src.buf, n);
  }
  release_source(&src);
  return out;
}

static PyObject *decode_with(const codec *c, PyObject *module, PyObject *arg) {
  PyObject *error = get_state(module)->error;
  Py_buffer src;
  if (get_source(arg, &src, error) < 0) return NULL;
  size_t n = (size_t)src.len;
  size_t capacity = c->decode_capacity(n);
  PyObject *out = PyBytes_FromStringAndSize(NULL, (Py_ssize_t)capacity);
  if (out == NULL) {
    release_source(&src);
    return NULL;
  }
  uint8_t *dst = (uint8_t *)PyBytes_AS_STRING(out);
  ptrdiff_t got;
  if (n >= NOGIL_THRESHOLD && (PyBytes_CheckExact(arg) || PyUnicode_Check(arg))) {
    Py_BEGIN_ALLOW_THREADS
    got = c->decode(dst, src.buf, n);
    Py_END_ALLOW_THREADS
  } else {
    got = c->decode(dst, src.buf, n);
  }
  release_source(&src);
  if (got < 0) {
    Py_DECREF(out);
    PyErr_SetString(error, c->invalid);
    return NULL;
  }
  if ((size_t)got != capacity && _PyBytes_Resize(&out, (Py_ssize_t)got) < 0)
    return NULL;
  return out;
}

static PyObject *vb64_py_encode(PyObject *Py_UNUSED(module), PyObject *arg) {
  return encode_with(&std_codec, arg);
}
static PyObject *vb64_py_decode(PyObject *module, PyObject *arg) {
  return decode_with(&std_codec, module, arg);
}
static PyObject *vb64_py_encode_url(PyObject *Py_UNUSED(module), PyObject *arg) {
  return encode_with(&url_codec, arg);
}
static PyObject *vb64_py_decode_url(PyObject *module, PyObject *arg) {
  return decode_with(&url_codec, module, arg);
}

static PyObject *vb64_py_impl(PyObject *Py_UNUSED(module), PyObject *Py_UNUSED(unused)) {
  return PyUnicode_FromString(vb64_impl());
}

static PyMethodDef vb64_methods[] = {
    {"encode", vb64_py_encode, METH_O,
     "encode(data, /)\n--\n\n"
     "Return the padded RFC 4648 base64 encoding of a bytes-like object.\n"
     "Keep the input stable throughout the call."},
    {"decode", vb64_py_decode, METH_O,
     "decode(data, /)\n--\n\n"
     "Strictly decode padded RFC 4648 base64 from a bytes-like object or\n"
     "ASCII str. Raises vb64.Error on any non-alphabet character (including\n"
     "whitespace), bad padding or non-zero trailing bits. The wrapper branches\n"
     "on validity and output length. Keep the input stable throughout the call."},
    {"encode_url", vb64_py_encode_url, METH_O,
     "encode_url(data, /)\n--\n\n"
     "Return the unpadded base64url encoding of a bytes-like object, as used\n"
     "in JWTs. Keep the input stable throughout the call."},
    {"decode_url", vb64_py_decode_url, METH_O,
     "decode_url(data, /)\n--\n\n"
     "Strictly decode unpadded base64url from a bytes-like object or ASCII\n"
     "str. Raises vb64.Error on padding, on + and /, and on everything that\n"
     "decode rejects. Keep the input stable throughout the call."},
    {"impl", vb64_py_impl, METH_NOARGS,
     "impl()\n--\n\nName of the implementation selected at runtime."},
    {NULL, NULL, 0, NULL},
};

static int vb64_exec(PyObject *module) {
  PyObject *binascii = PyImport_ImportModule("binascii");
  if (binascii == NULL) return -1;
  PyObject *base = PyObject_GetAttrString(binascii, "Error");
  Py_DECREF(binascii);
  if (base == NULL) return -1;
  module_state *st = get_state(module);
  st->error = PyErr_NewExceptionWithDoc(
      "vb64.Error", "Raised when input is not strict base64 of the expected form.", base, NULL);
  Py_DECREF(base);
  if (st->error == NULL) return -1;
  Py_INCREF(st->error);
  if (PyModule_AddObject(module, "Error", st->error) < 0) {
    Py_DECREF(st->error);
    return -1;
  }
  return 0;
}

static int vb64_traverse(PyObject *module, visitproc visit, void *arg) {
  Py_VISIT(get_state(module)->error);
  return 0;
}

static int vb64_clear(PyObject *module) {
  Py_CLEAR(get_state(module)->error);
  return 0;
}

static void vb64_free(void *module) { vb64_clear((PyObject *)module); }

static PyModuleDef_Slot vb64_slots[] = {
    {Py_mod_exec, vb64_exec},
#ifdef Py_mod_multiple_interpreters
    {Py_mod_multiple_interpreters, Py_MOD_PER_INTERPRETER_GIL_SUPPORTED},
#endif
    {0, NULL},
};

static struct PyModuleDef vb64_module = {
    PyModuleDef_HEAD_INIT,
    .m_name = "vb64._vb64",
    .m_size = sizeof(module_state),
    .m_methods = vb64_methods,
    .m_slots = vb64_slots,
    .m_traverse = vb64_traverse,
    .m_clear = vb64_clear,
    .m_free = vb64_free,
};

PyMODINIT_FUNC PyInit__vb64(void) { return PyModuleDef_Init(&vb64_module); }
