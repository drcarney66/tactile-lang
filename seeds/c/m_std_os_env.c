/* module: std::os::env */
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
extern void *memmove(void *, const void *, tl_usize);
extern void *memset(void *, int, tl_usize);
extern tl_slice_argv tl_a64_rt_argv(void);
extern void tl_a64_trap(u64);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static u64 tl_sub_u64(u64 a,u64 b){if(a<b){tl_a64_trap(5UL);}return a-b;}
static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
void tl_std_os_env__args(u8 *__ret);
void tl_std_os_env__ffi_rt_argv(u8 *__ret);
u64 tl_std_os_env__len__96f005b4(u8 *p0);
void tl_std_os_env__next__e8b8f6f3(u8 *__ret, u8 *p0);

/* std::os::env::args */
void tl_std_os_env__args(u8 *__ret){
 u64 v2=0;
 u64 v0[2],v1[2],v3[4];
 tl_std_os_env__ffi_rt_argv((u8*)v1);
 tl_memmove((u8*)v0,(u8*)v1,16u);
 v2=tl_lang_slice__len__1de54fcb((u8*)v0);
 memset((u8*)v3,0,32u);
 tl_memmove((u8*)v3,(u8*)v0,16u);
 tl_st_u64(tl_ptr_add((u8*)v3,16UL),0UL);
 tl_st_u64(tl_ptr_add((u8*)v3,24UL),v2);
 tl_memcpy(__ret,(u8*)v3,32u);
 return;
}
/* std::os::env::ffi_rt_argv */
void tl_std_os_env__ffi_rt_argv(u8 *__ret){
 tl_slice_argv _r = tl_a64_rt_argv();
 tl_st_ptr(__ret, (u8 *)(tl_usize)_r.ptr);
 tl_st_u64(__ret + 8, (u64)_r.len);
}
/* <std::os::env::ArgsOs>::len */
u64 tl_std_os_env__len__96f005b4(u8 *p0){
 return tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,24UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
}
/* <std::os::env::ArgsOs as Iterator>::next */
void tl_std_os_env__next__e8b8f6f3(u8 *__ret, u8 *p0){
 u8 *v8=0,*v10=0,*v11=0,*v12=0,*v15=0;
 u64 v1[3],v13[2];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))<(tl_ld_u64(tl_ptr_add(p0,24UL)))?1u:0u)))==0u) goto L0;
 v8=p0;
 v10=tl_ptr_add(p0,16UL);
 v11=tl_ld_ptr(v8);
 tl_bounds((u64)(tl_ld_u64(v10)),tl_ld_u64(v8+8));
 v12=tl_ptr_add(v11,(u64)(tl_ld_u64(v10))*16UL);
 tl_memmove((u8*)v13,v12,16u);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 memset((u8*)v1,0,24u);
 tl_st_u32((u8*)v1,1u);
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v13,16u);
 goto L1;
L0:;
 memset((u8*)v1,0,24u);
 tl_st_u32((u8*)v1,0u);
L1:;
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
