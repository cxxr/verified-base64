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

static int get_source(PyObject *obj, Py_buffer *view, int allow_str) {
  if (allow_str && PyUnicode_Check(obj)) {
    if (!PyUnicode_IS_ASCII(obj)) {
      PyErr_SetString(PyExc_ValueError,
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

static PyObject *vb64_py_encode(PyObject *Py_UNUSED(module), PyObject *arg) {
  Py_buffer src;
  if (get_source(arg, &src, 0) < 0) return NULL;
  size_t n = (size_t)src.len;
  if (n > (size_t)(PY_SSIZE_T_MAX / 4) * 3) {
    release_source(&src);
    return PyErr_NoMemory();
  }
  PyObject *out = PyBytes_FromStringAndSize(NULL, (Py_ssize_t)VB64_ENCODED_LEN(n));
  if (out == NULL) {
    release_source(&src);
    return NULL;
  }
  uint8_t *dst = (uint8_t *)PyBytes_AS_STRING(out);
  if (n >= NOGIL_THRESHOLD && PyBytes_CheckExact(arg)) {
    Py_BEGIN_ALLOW_THREADS
    vb64_encode(dst, src.buf, n);
    Py_END_ALLOW_THREADS
  } else {
    vb64_encode(dst, src.buf, n);
  }
  release_source(&src);
  return out;
}

static PyObject *vb64_py_decode(PyObject *module, PyObject *arg) {
  Py_buffer src;
  if (get_source(arg, &src, 1) < 0) return NULL;
  size_t n = (size_t)src.len;
  PyObject *out = PyBytes_FromStringAndSize(NULL, (Py_ssize_t)VB64_DECODE_CAPACITY(n));
  if (out == NULL) {
    release_source(&src);
    return NULL;
  }
  uint8_t *dst = (uint8_t *)PyBytes_AS_STRING(out);
  ptrdiff_t got;
  if (n >= NOGIL_THRESHOLD && (PyBytes_CheckExact(arg) || PyUnicode_Check(arg))) {
    Py_BEGIN_ALLOW_THREADS
    got = vb64_decode(dst, src.buf, n);
    Py_END_ALLOW_THREADS
  } else {
    got = vb64_decode(dst, src.buf, n);
  }
  release_source(&src);
  if (got < 0) {
    Py_DECREF(out);
    PyErr_SetString(get_state(module)->error, "invalid base64 input");
    return NULL;
  }
  if ((size_t)got != VB64_DECODE_CAPACITY(n) &&
      _PyBytes_Resize(&out, (Py_ssize_t)got) < 0)
    return NULL;
  return out;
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
      "vb64.Error", "Raised when input is not strict padded base64.", base, NULL);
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
};

PyMODINIT_FUNC PyInit__vb64(void) { return PyModuleDef_Init(&vb64_module); }
