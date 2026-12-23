#ifndef KESTREL_GMP_H
#define KESTREL_GMP_H

/* Declarations for the arithmetic operations used by Kestrel. The target
   is the GNU MP 64-bit limb ABI on x86-64 Linux. */
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef unsigned long mp_limb_t;
typedef unsigned long mp_bitcnt_t;
typedef struct { int _mp_alloc, _mp_size; mp_limb_t *_mp_d; } __mpz_struct;
typedef struct { __mpz_struct _mp_num, _mp_den; } __mpq_struct;
typedef __mpz_struct mpz_t[1];
typedef __mpq_struct mpq_t[1];
typedef __mpz_struct *mpz_ptr;
typedef __mpq_struct *mpq_ptr;
typedef const __mpz_struct *mpz_srcptr;
typedef const __mpq_struct *mpq_srcptr;

#define mpq_numref(q) (&(q)->_mp_num)
#define mpq_denref(q) (&(q)->_mp_den)
#define mpz_sgn(z) (((z)->_mp_size > 0) - ((z)->_mp_size < 0))
#define mpq_sgn(q) mpz_sgn(mpq_numref(q))

#define GMP_DECL(type, name, args) type mp##name args __asm__("__gmp" #name)
#define GMP_Z2(op) GMP_DECL(void, z_##op, (mpz_ptr, mpz_srcptr, mpz_srcptr))
#define GMP_Q2(op) GMP_DECL(void, q_##op, (mpq_ptr, mpq_srcptr, mpq_srcptr))

GMP_DECL(void, z_init, (mpz_ptr));
GMP_DECL(void, z_clear, (mpz_ptr));
GMP_DECL(void, z_set, (mpz_ptr, mpz_srcptr));
GMP_DECL(void, z_set_si, (mpz_ptr, long));
GMP_DECL(void, z_set_ui, (mpz_ptr, unsigned long));
GMP_DECL(int, z_set_str, (mpz_ptr, const char *, int));
GMP_DECL(long, z_get_si, (mpz_srcptr));
GMP_DECL(unsigned long, z_get_ui, (mpz_srcptr));
GMP_DECL(int, z_cmp, (mpz_srcptr, mpz_srcptr));
GMP_DECL(int, z_cmp_si, (mpz_srcptr, long));
GMP_DECL(int, z_cmp_ui, (mpz_srcptr, unsigned long));
GMP_DECL(size_t, z_sizeinbase, (mpz_srcptr, int));
GMP_DECL(void, z_neg, (mpz_ptr, mpz_srcptr));
GMP_DECL(void, z_mul_2exp, (mpz_ptr, mpz_srcptr, mp_bitcnt_t));
GMP_DECL(void, z_fdiv_q_2exp, (mpz_ptr, mpz_srcptr, mp_bitcnt_t));
GMP_Z2(add);
GMP_Z2(mul);
GMP_Z2(xor);

GMP_DECL(void, q_init, (mpq_ptr));
GMP_DECL(void, q_clear, (mpq_ptr));
GMP_DECL(int, q_cmp, (mpq_srcptr, mpq_srcptr));
GMP_DECL(void, q_neg, (mpq_ptr, mpq_srcptr));
GMP_Q2(add);
GMP_Q2(sub);
GMP_Q2(mul);
GMP_Q2(div);

#undef GMP_DECL
#undef GMP_Z2
#undef GMP_Q2
#ifdef __cplusplus
}
#endif
#endif
