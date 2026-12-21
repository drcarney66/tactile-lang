/* module: lang::array */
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
extern void *memset(void *, int, tl_usize);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
void tl_lang_array__as_slice__47c3a7e3(u8 *__ret, u8 *p0);
void tl_lang_array__as_slice__62db63f6(u8 *__ret, u8 *p0);
void tl_lang_array__as_slice__84386530(u8 *__ret, u8 *p0);
void tl_lang_array__as_slice__c7fb98e7(u8 *__ret, u8 *p0);
void tl_lang_array__as_slice__e602ad9c(u8 *__ret, u8 *p0);
void tl_lang_array__copy__4f96dbbf(u8 *__ret, u8 *p0);
void tl_lang_array__copy__e9278443(u8 *__ret, u8 *p0);
u64 tl_lang_array__len__2d979533(u8 *p0);
u64 tl_lang_array__len__32cb7bd2(u8 *p0);
u64 tl_lang_array__len__382a81e4(u8 *p0);
u64 tl_lang_array__len__66f8eb78(u8 *p0);
u64 tl_lang_array__len__69f0a74d(u8 *p0);
u64 tl_lang_array__len__b2026aa1(u8 *p0);
void tl_lang_array__splat__1b5ea423(u8 *__ret, const u8 *p0);
void tl_lang_array__splat__3226d9f9(u8 *__ret, u8 p0);
void tl_lang_array__splat__519f4087(u8 *__ret, u8 p0);
void tl_lang_array__splat__6930940b(u8 *__ret, u8 p0);
void tl_lang_array__splat__d1b2f9e6(u8 *__ret, u32 p0);

/* <[u32; 2]>::as_slice<2, u32> */
void tl_lang_array__as_slice__47c3a7e3(u8 *__ret, u8 *p0){
 tl_st_ptr(__ret, p0);
 tl_st_u64(__ret + 8, 2UL);
}
/* <[u8; 32]>::as_slice<32, u8> */
void tl_lang_array__as_slice__62db63f6(u8 *__ret, u8 *p0){
 tl_st_ptr(__ret, p0);
 tl_st_u64(__ret + 8, 32UL);
}
/* <[compiler::driver::c_lower::CVal; 1]>::as_slice<1, compiler::driver::c_lower::CVal> */
void tl_lang_array__as_slice__84386530(u8 *__ret, u8 *p0){
 tl_st_ptr(__ret, p0);
 tl_st_u64(__ret + 8, 1UL);
}
/* <[u8; 4]>::as_slice<4, u8> */
void tl_lang_array__as_slice__c7fb98e7(u8 *__ret, u8 *p0){
 tl_st_ptr(__ret, p0);
 tl_st_u64(__ret + 8, 4UL);
}
/* <[u8; 4096]>::as_slice<4096, u8> */
void tl_lang_array__as_slice__e602ad9c(u8 *__ret, u8 *p0){
 tl_st_ptr(__ret, p0);
 tl_st_u64(__ret + 8, 4096UL);
}
/* <[u8; 32] as Copy>::copy<32, u8> */
void tl_lang_array__copy__4f96dbbf(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 32u);
}
/* <[u32; 16] as Copy>::copy<16, u32> */
void tl_lang_array__copy__e9278443(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 64u);
}
/* <[str; 12]>::len<12, str> */
u64 tl_lang_array__len__2d979533(u8 *p0){
 (void)p0; return 12UL;
}
/* <[str; 39]>::len<39, str> */
u64 tl_lang_array__len__32cb7bd2(u8 *p0){
 (void)p0; return 39UL;
}
/* <[str; 4]>::len<4, str> */
u64 tl_lang_array__len__382a81e4(u8 *p0){
 (void)p0; return 4UL;
}
/* <[str; 8]>::len<8, str> */
u64 tl_lang_array__len__66f8eb78(u8 *p0){
 (void)p0; return 8UL;
}
/* <[str; 10]>::len<10, str> */
u64 tl_lang_array__len__69f0a74d(u8 *p0){
 (void)p0; return 10UL;
}
/* <[str; 25]>::len<25, str> */
u64 tl_lang_array__len__b2026aa1(u8 *p0){
 (void)p0; return 25UL;
}
/* lang::array::splat<54, [u32; 8]> */
void tl_lang_array__splat__1b5ea423(u8 *__ret, const u8 *p0){
 for (u64 _i = 0UL; _i < 54UL; _i++) {
  tl_memcpy(tl_ptr_add(__ret, _i * 32UL), p0, 32u);
 }
}
/* lang::array::splat<64, u8> */
void tl_lang_array__splat__3226d9f9(u8 *__ret, u8 p0){
 memset(__ret, (int)(u8)p0, 64u);
}
/* lang::array::splat<144, u8> */
void tl_lang_array__splat__519f4087(u8 *__ret, u8 p0){
 memset(__ret, (int)(u8)p0, 144u);
}
/* lang::array::splat<4096, u8> */
void tl_lang_array__splat__6930940b(u8 *__ret, u8 p0){
 memset(__ret, (int)(u8)p0, 4096u);
}
/* lang::array::splat<8, u32> */
void tl_lang_array__splat__d1b2f9e6(u8 *__ret, u32 p0){
 for (u64 _i = 0UL; _i < 8UL; _i++) {
  tl_st_u32(tl_ptr_add(__ret, _i * 4UL), p0);
 }
}
