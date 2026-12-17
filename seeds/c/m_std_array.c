/* module: std::array */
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
extern u32 tl_a64_fail_is_active(void);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static tl_fn_ptr tl_ld_fn(const u8 *p){tl_fn_ptr v;memcpy(&v,p,sizeof(tl_fn_ptr));return v;}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
void tl_std_array__prim_array_update_slice__015ed583(u8 *p0, const u8 *p1);
void tl_std_array__prim_array_update_slice__e1e8e3a3(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_array__update_slice__3b658520(u8 *p0, const u8 *p1);
void tl_std_array__update_slice__f2f650ff(u8 *__ret, u8 *p0, const u8 *p1);

/* std::array::prim_array_update_slice<(u64, u64), 4096, (), u8> */
void tl_std_array__prim_array_update_slice__015ed583(u8 *p0, const u8 *p1){
 u64 _sl[2];
 tl_st_ptr((u8 *)_sl, p0); tl_st_u64((u8 *)_sl + 8, 4096UL);
 ((void (*)(u8 *, const u8 *))tl_ld_fn(p1))(tl_ld_ptr(p1 + 8), (const u8 *)_sl);
}
/* std::array::prim_array_update_slice<(u64, u64), 4096, lang::result::Result<usize, std::os::io::OsError>, u8> */
void tl_std_array__prim_array_update_slice__e1e8e3a3(u8 *__ret, u8 *p0, const u8 *p1){
 u64 _sl[2];
 tl_st_ptr((u8 *)_sl, p0); tl_st_u64((u8 *)_sl + 8, 4096UL);
 ((void (*)(u8 *, u8 *, const u8 *))tl_ld_fn(p1))(__ret, tl_ld_ptr(p1 + 8), (const u8 *)_sl);
}
/* <[u8; 4096]>::update_slice<(u64, u64), 4096, u8> */
void tl_std_array__update_slice__3b658520(u8 *p0, const u8 *p1){
 u64 v1[2];
 tl_memcpy(v1,p1,16u);
 tl_std_array__prim_array_update_slice__015ed583(p0,(u8*)v1);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <[u8; 4096]>::update_slice<(u64, u64), 4096, lang::result::Result<usize, std::os::io::OsError>, u8> */
void tl_std_array__update_slice__f2f650ff(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v1[2],v2[2];
 tl_memcpy(v1,p1,16u);
 tl_std_array__prim_array_update_slice__e1e8e3a3((u8*)v2,p0,(u8*)v1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
L0:;
 return;
}
