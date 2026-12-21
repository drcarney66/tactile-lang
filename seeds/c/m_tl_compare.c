/* module: tl_compare */
typedef signed char i8;
typedef unsigned char u8;
typedef short i16;
typedef unsigned short u16;
typedef int i32;
typedef unsigned int u32;
typedef long i64;
typedef unsigned long u64;
typedef unsigned long tl_usize;
typedef long tl_isize;
typedef char tl_chk_u8[sizeof(u8)==1?1:-1];
typedef char tl_chk_u16[sizeof(u16)==2?1:-1];
typedef char tl_chk_u32[sizeof(u32)==4?1:-1];
typedef char tl_chk_u64[sizeof(u64)==8?1:-1];
typedef char tl_chk_ptr[sizeof(void *)==8?1:-1];
typedef struct { const u8 *ptr; tl_usize len; } tl_slice_u8;
typedef struct { const tl_slice_u8 *ptr; tl_usize len; } tl_slice_argv;
typedef struct { tl_slice_u8 key; tl_slice_u8 val; } tl_env_pair;
typedef struct { const tl_env_pair *ptr; tl_usize len; } tl_slice_envp;
typedef void (*tl_eff_fn)(void *ctx, const void *arg, void *ret);
typedef struct tl_eff_frame { struct tl_eff_frame *prev; u64 op_tag; tl_eff_fn fn; void *ctx; } tl_eff_frame;
typedef struct tl_fail_frame { struct tl_fail_frame *prev; tl_eff_frame *saved_eff_top; void *payload_dst; tl_usize payload_size; u64 type_tag; u32 caught; u32 _pad; } tl_fail_frame;
typedef void (*tl_fn_ptr)(void);
extern int memcmp(const void *, const void *, tl_usize);
extern void *memcpy(void *, const void *, tl_usize);
static int tl_memcmp(const void *a, const void *b, tl_usize n){return n>0UL?memcmp(a,b,n):0;}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
extern u8 tl_compiler_front_lex__eq__6df2dcc1(u8 *p0, u8 *p1);
u8 tl_eq__2fa5d591335ecccb(u8 *p0, u8 *p1);
u8 tl_eq__381f50eaa9643ec8(u8 *p0, u8 *p1);
u8 tl_eq__630ef5a5b023230a(u8 *p0, u8 *p1);
u8 tl_eq__6de4440645216feb(u8 *p0, u8 *p1);
u8 tl_eq__7effaa629ac48035(u8 *p0, u8 *p1);
u8 tl_eq__82ee0808bf07d5ba(u8 *p0, u8 *p1);
u8 tl_eq__b52e148e70f343f1(u8 *p0, u8 *p1);
u8 tl_eq__cedb1da5cdc00f6e(u8 *p0, u8 *p1);
u8 tl_eq__eeb409bfde21259c(u8 *p0, u8 *p1);

/* == lang::option::Option<usize> */
u8 tl_eq__2fa5d591335ecccb(u8 *p0, u8 *p1){
 u32 t = tl_ld_u32(p0);
 if (t != tl_ld_u32(p1)) return 0u;
 switch (t) {
 case 1u:
 if (!(u8)(tl_ld_u64(tl_ptr_add(p0, 8UL)) == tl_ld_u64(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 default: break;
 }
 return 1u;
}
/* == compiler::front::lex::TokKind */
u8 tl_eq__381f50eaa9643ec8(u8 *p0, u8 *p1){
 u32 t = tl_ld_u32(p0);
 if (t != tl_ld_u32(p1)) return 0u;
 switch (t) {
 case 0u:
 if (!tl_eq__6de4440645216feb(tl_ptr_add(p0, 8UL), tl_ptr_add(p1, 8UL))) return 0u;
  break;
 case 2u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 3u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 5u:
 if (!tl_eq__630ef5a5b023230a(tl_ptr_add(p0, 8UL), tl_ptr_add(p1, 8UL))) return 0u;
  break;
 case 6u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 7u:
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 8UL)) == tl_ld_u8(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 9u:
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 8UL)) == tl_ld_u8(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 11u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 12u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 13u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 14u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 15u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 8UL)) == tl_ld_u32(tl_ptr_add(p1, 8UL)) ? 1u : 0u)) return 0u;
  break;
 case 16u:
 if (!tl_eq__82ee0808bf07d5ba(tl_ptr_add(p0, 8UL), tl_ptr_add(p1, 8UL))) return 0u;
  break;
 default: break;
 }
 return 1u;
}
/* == compiler::front::lex::IntLitData */
u8 tl_eq__630ef5a5b023230a(u8 *p0, u8 *p1){
 if (!(u8)(tl_ld_u32(p0) == tl_ld_u32(p1) ? 1u : 0u)) return 0u;
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 4UL)) == tl_ld_u32(tl_ptr_add(p1, 4UL)) ? 1u : 0u)) return 0u;
 if (!tl_compiler_front_lex__eq__6df2dcc1(tl_ptr_add(p0, 8UL), tl_ptr_add(p1, 8UL))) return 0u;
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 20UL)) == tl_ld_u8(tl_ptr_add(p1, 20UL)) ? 1u : 0u)) return 0u;
 if (!tl_eq__2fa5d591335ecccb(tl_ptr_add(p0, 24UL), tl_ptr_add(p1, 24UL))) return 0u;
 return 1u;
}
/* == lang::option::Option<u32> */
u8 tl_eq__6de4440645216feb(u8 *p0, u8 *p1){
 u32 t = tl_ld_u32(p0);
 if (t != tl_ld_u32(p1)) return 0u;
 switch (t) {
 case 1u:
 if (!(u8)(tl_ld_u32(tl_ptr_add(p0, 4UL)) == tl_ld_u32(tl_ptr_add(p1, 4UL)) ? 1u : 0u)) return 0u;
  break;
 default: break;
 }
 return 1u;
}
/* == compiler::front::lex::Token */
u8 tl_eq__7effaa629ac48035(u8 *p0, u8 *p1){
 if (!tl_eq__381f50eaa9643ec8(p0, p1)) return 0u;
 if (!tl_compiler_front_lex__eq__6df2dcc1(tl_ptr_add(p0, 48UL), tl_ptr_add(p1, 48UL))) return 0u;
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 60UL)) == tl_ld_u8(tl_ptr_add(p1, 60UL)) ? 1u : 0u)) return 0u;
 return 1u;
}
/* == compiler::front::lex::LexErrKind */
u8 tl_eq__82ee0808bf07d5ba(u8 *p0, u8 *p1){
 u32 t = tl_ld_u32(p0);
 if (t != tl_ld_u32(p1)) return 0u;
 switch (t) {
 case 0u:
 if (!tl_compiler_front_lex__eq__6df2dcc1(tl_ptr_add(p0, 4UL), tl_ptr_add(p1, 4UL))) return 0u;
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 16UL)) == tl_ld_u8(tl_ptr_add(p1, 16UL)) ? 1u : 0u)) return 0u;
  break;
 case 1u:
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 4UL)) == tl_ld_u8(tl_ptr_add(p1, 4UL)) ? 1u : 0u)) return 0u;
  break;
 case 4u:
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 4UL)) == tl_ld_u8(tl_ptr_add(p1, 4UL)) ? 1u : 0u)) return 0u;
  break;
 default: break;
 }
 return 1u;
}
/* == compiler::front::parse::SplitPending */
u8 tl_eq__b52e148e70f343f1(u8 *p0, u8 *p1){
 u32 t = tl_ld_u32(p0);
 if (t != tl_ld_u32(p1)) return 0u;
 switch (t) {
 case 1u:
 if (!tl_eq__7effaa629ac48035(tl_ptr_add(p0, 8UL), tl_ptr_add(p1, 8UL))) return 0u;
  break;
 default: break;
 }
 return 1u;
}
/* == [u8] */
u8 tl_eq__cedb1da5cdc00f6e(u8 *p0, u8 *p1){
 u64 n = tl_ld_u64(tl_ptr_add(p0, 8UL));
 if (n != tl_ld_u64(tl_ptr_add(p1, 8UL))) return 0u;
 u8 *x = tl_ld_ptr(p0), *y = tl_ld_ptr(p1);
 return (u8)(tl_memcmp(x, y, (tl_usize)(n * 1UL)) == 0 ? 1u : 0u);
}
/* == lang::option::Option<u8> */
u8 tl_eq__eeb409bfde21259c(u8 *p0, u8 *p1){
 u32 t = tl_ld_u32(p0);
 if (t != tl_ld_u32(p1)) return 0u;
 switch (t) {
 case 1u:
 if (!(u8)(tl_ld_u8(tl_ptr_add(p0, 4UL)) == tl_ld_u8(tl_ptr_add(p1, 4UL)) ? 1u : 0u)) return 0u;
  break;
 default: break;
 }
 return 1u;
}
