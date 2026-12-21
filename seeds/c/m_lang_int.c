/* module: lang::int */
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
extern void *memcpy(void *, const void *, tl_usize);
extern void tl_a64_trap(u64);
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static i32 tl_u32_to_i32(u32 u){i32 r;memcpy(&r,&u,4);return r;}
static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}
static u32 tl_wadd_u32(u32 a,u32 b){return a+b;}
static u32 tl_wsub_u32(u32 a,u32 b){return a-b;}
static u32 tl_wmul_u32(u32 a,u32 b){return a*b;}
static i32 tl_wsub_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a-(u32)b);}
static u64 tl_wshl_u64(u64 a,u64 s){return a<<(s&63UL);}
static u64 tl_wshr_u64(u64 a,u64 s){return a>>(s&63UL);}
static u64 tl_wadd_u64(u64 a,u64 b){return a+b;}
static u64 tl_wsub_u64(u64 a,u64 b){return a-b;}
static u64 tl_wmul_u64(u64 a,u64 b){return a*b;}
i64 tl_lang_int__cast_signed__2a90f52b(u64 p0);
i32 tl_lang_int__cast_signed__564cf4e2(u32 p0);
u64 tl_lang_int__cast_unsigned__6c098a96(i64 p0);
u32 tl_lang_int__cast_unsigned__9f0022db(i32 p0);
u64 tl_lang_int__copy__2010e18a(u8 *p0);
u8 tl_lang_int__copy__af80c049(u8 *p0);
u32 tl_lang_int__copy__c1452c4e(u8 *p0);
u8 tl_lang_int__eq__451395fa(u8 *p0, u8 *p1);
u8 tl_lang_int__eq__8cf1b47b(u8 *p0, u8 *p1);
u8 tl_lang_int__eq__b660d9e5(u8 *p0, u8 *p1);
u32 tl_lang_int__narrow__01afc019(u64 p0);
u64 tl_lang_int__narrow__8ac038cd(u64 p0);
i32 tl_lang_int__narrow__c1d8f651(i64 p0);
u64 tl_lang_int__narrow__e67241dd(i64 p0);
u8 tl_lang_int__narrow__fbd584d7(u64 p0);
u8 tl_lang_int__prim_eq__786036a8(u8 p0, u8 p1);
u8 tl_lang_int__prim_eq__ad8aaa36(u64 p0, u64 p1);
u8 tl_lang_int__prim_eq__ff2eb2a1(u32 p0, u32 p1);
u32 tl_lang_int__truncate__2ec9c038(u64 p0);
u8 tl_lang_int__truncate__3dd056c8(u64 p0);
u16 tl_lang_int__truncate__cda6a91c(u64 p0);
u8 tl_lang_int__truncate__cfd7a7ac(u16 p0);
u8 tl_lang_int__truncate__d4560a68(u32 p0);
u64 tl_lang_int__wrapping_add__983b1408(u64 p0, u64 p1);
u32 tl_lang_int__wrapping_add__cabc8150(u32 p0, u32 p1);
u64 tl_lang_int__wrapping_mul__197084a3(u64 p0, u64 p1);
u32 tl_lang_int__wrapping_mul__4bce12b7(u32 p0, u32 p1);
u64 tl_lang_int__wrapping_shl__c0a4e181(u64 p0, u32 p1);
u64 tl_lang_int__wrapping_shr__e3ed48a7(u64 p0, u32 p1);
u64 tl_lang_int__wrapping_sub__1c703cd7(u64 p0, u64 p1);
i32 tl_lang_int__wrapping_sub__beca01e3(i32 p0, i32 p1);
u32 tl_lang_int__wrapping_sub__dff8366b(u32 p0, u32 p1);

/* <u64>::cast_signed */
i64 tl_lang_int__cast_signed__2a90f52b(u64 p0){
 return tl_u64_to_i64(((u64)(p0)));
}
/* <u32>::cast_signed */
i32 tl_lang_int__cast_signed__564cf4e2(u32 p0){
 return tl_u32_to_i32((u32)(((u64)(p0))));
}
/* <i64>::cast_unsigned */
u64 tl_lang_int__cast_unsigned__6c098a96(i64 p0){
 return ((u64)(i64)(p0));
}
/* <i32>::cast_unsigned */
u32 tl_lang_int__cast_unsigned__9f0022db(i32 p0){
 return (u32)(((u64)(i64)(p0)));
}
/* <usize as Copy>::copy */
u64 tl_lang_int__copy__2010e18a(u8 *p0){
 return tl_ld_u64(p0);
}
/* <u8 as Copy>::copy */
u8 tl_lang_int__copy__af80c049(u8 *p0){
 return tl_ld_u8(p0);
}
/* <u32 as Copy>::copy */
u32 tl_lang_int__copy__c1452c4e(u8 *p0){
 return tl_ld_u32(p0);
}
/* <u32 as Eq>::eq */
u8 tl_lang_int__eq__451395fa(u8 *p0, u8 *p1){
 return tl_lang_int__prim_eq__ff2eb2a1(tl_ld_u32(p0),tl_ld_u32(p1));
}
/* <u8 as Eq>::eq */
u8 tl_lang_int__eq__8cf1b47b(u8 *p0, u8 *p1){
 return tl_lang_int__prim_eq__786036a8(tl_ld_u8(p0),tl_ld_u8(p1));
}
/* <u64 as Eq>::eq */
u8 tl_lang_int__eq__b660d9e5(u8 *p0, u8 *p1){
 return tl_lang_int__prim_eq__ad8aaa36(tl_ld_u64(p0),tl_ld_u64(p1));
}
/* <u32>::narrow<u64> */
u32 tl_lang_int__narrow__01afc019(u64 p0){
 if ((u64)p0>4294967295UL) tl_a64_trap(7UL);
 return (u32)(((u64)(p0)));
}
/* <usize>::narrow<u64> */
u64 tl_lang_int__narrow__8ac038cd(u64 p0){
 return ((u64)(p0));
}
/* <i32>::narrow<isize> */
i32 tl_lang_int__narrow__c1d8f651(i64 p0){
 if ((i64)p0<-2147483647L-1L||(i64)p0>2147483647L) tl_a64_trap(7UL);
 return tl_u32_to_i32((u32)(((u64)(i64)(p0))));
}
/* <usize>::narrow<isize> */
u64 tl_lang_int__narrow__e67241dd(i64 p0){
 if (p0<0) tl_a64_trap(7UL);
 return ((u64)(i64)(p0));
}
/* <u8>::narrow<usize> */
u8 tl_lang_int__narrow__fbd584d7(u64 p0){
 if ((u64)p0>255UL) tl_a64_trap(7UL);
 return (u8)(((u64)(p0)));
}
/* <u8>::prim_eq */
u8 tl_lang_int__prim_eq__786036a8(u8 p0, u8 p1){
 return (u8)((p0) == (p1) ? 1u : 0u);
}
/* <u64>::prim_eq */
u8 tl_lang_int__prim_eq__ad8aaa36(u64 p0, u64 p1){
 return (u8)((p0) == (p1) ? 1u : 0u);
}
/* <u32>::prim_eq */
u8 tl_lang_int__prim_eq__ff2eb2a1(u32 p0, u32 p1){
 return (u8)((p0) == (p1) ? 1u : 0u);
}
/* <u32>::truncate<u64> */
u32 tl_lang_int__truncate__2ec9c038(u64 p0){
 return (u32)(((u64)(p0)));
}
/* <u8>::truncate<u64> */
u8 tl_lang_int__truncate__3dd056c8(u64 p0){
 return (u8)(((u64)(p0)));
}
/* <u16>::truncate<u64> */
u16 tl_lang_int__truncate__cda6a91c(u64 p0){
 return (u16)(((u64)(p0)));
}
/* <u8>::truncate<u16> */
u8 tl_lang_int__truncate__cfd7a7ac(u16 p0){
 return (u8)(((u64)(p0)));
}
/* <u8>::truncate<u32> */
u8 tl_lang_int__truncate__d4560a68(u32 p0){
 return (u8)(((u64)(p0)));
}
/* <usize>::wrapping_add */
u64 tl_lang_int__wrapping_add__983b1408(u64 p0, u64 p1){
 return tl_wadd_u64(p0, p1);
}
/* <u32>::wrapping_add */
u32 tl_lang_int__wrapping_add__cabc8150(u32 p0, u32 p1){
 return tl_wadd_u32(p0, p1);
}
/* <u64>::wrapping_mul */
u64 tl_lang_int__wrapping_mul__197084a3(u64 p0, u64 p1){
 return tl_wmul_u64(p0, p1);
}
/* <u32>::wrapping_mul */
u32 tl_lang_int__wrapping_mul__4bce12b7(u32 p0, u32 p1){
 return tl_wmul_u32(p0, p1);
}
/* <u64>::wrapping_shl */
u64 tl_lang_int__wrapping_shl__c0a4e181(u64 p0, u32 p1){
 return tl_wshl_u64(p0, (u64)(p1));
}
/* <u64>::wrapping_shr */
u64 tl_lang_int__wrapping_shr__e3ed48a7(u64 p0, u32 p1){
 return tl_wshr_u64(p0, (u64)(p1));
}
/* <u64>::wrapping_sub */
u64 tl_lang_int__wrapping_sub__1c703cd7(u64 p0, u64 p1){
 return tl_wsub_u64(p0, p1);
}
/* <i32>::wrapping_sub */
i32 tl_lang_int__wrapping_sub__beca01e3(i32 p0, i32 p1){
 return tl_wsub_i32(p0, p1);
}
/* <u32>::wrapping_sub */
u32 tl_lang_int__wrapping_sub__dff8366b(u32 p0, u32 p1){
 return tl_wsub_u32(p0, p1);
}
