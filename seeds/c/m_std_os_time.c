/* module: std::os::time */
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
extern i32 tl_a64_sys_clock_gettime(i32, void *);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static i64 tl_ld_i64(const u8 *p){i64 v;memcpy(&v,p,8);return v;}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_i64(u8 *p, i64 v){memcpy(p,&v,8);}
static i32 tl_u32_to_i32(u32 u){i32 r;memcpy(&r,&u,4);return r;}
static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}
static i32 tl_neg_i32(i32 a){return tl_u32_to_i32(0u-(u32)a);}
extern u64 tl_lang_int__cast_unsigned__6c098a96(i64 p0);
extern void tl_std_num__checked_add__94ff9399(u8 *__ret, u64 p0, u64 p1);
extern void tl_std_num__checked_mul__6953b92a(u8 *__ret, u64 p0, u64 p1);
extern void tl_std_os_io__from_errno__8909b791(u8 *__ret, i32 p0);
extern void tl_std_os_io__from_neg_i32__a129ec76(u8 *__ret, i32 p0);
void tl_std_os_time__clock_gettime(u8 *__ret, i32 p0);
void tl_std_os_time__default__b817d193(u8 *__ret);
void tl_std_os_time__monotonic_ns(u8 *__ret);
i32 tl_std_os_time__sys_clock_gettime(i32 p0, u8 *p1);
void tl_std_os_time__timespec_to_nanos(u8 *__ret, const u8 *p0);

/* std::os::time::clock_gettime */
void tl_std_os_time__clock_gettime(u8 *__ret, i32 p0){
 i32 v5=0;
 u64 v1[2],v2[2],v6[3],v14[1],v17[1];
 tl_std_os_time__default__b817d193((u8*)v1);
 tl_memmove((u8*)v2,(u8*)v1,16u);
 v5=tl_std_os_time__sys_clock_gettime(p0,(u8*)v2);
 if((((u8)((v5)==(tl_u32_to_i32((u32)0u))?1u:0u)))==0u) goto L0;
 memset((u8*)v6,0,24u);
 tl_st_u32((u8*)v6,0u);
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v2,16u);
 goto L1;
L0:;
 if((((u8)((v5)>=(tl_neg_i32(tl_u32_to_i32((u32)4095u)))?1u:0u)))==0u) goto L2;
 memset((u8*)v6,0,24u);
 tl_st_u32((u8*)v6,1u);
 tl_std_os_io__from_neg_i32__a129ec76((u8*)v14,v5);
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v14,4u);
 goto L3;
L2:;
 memset((u8*)v6,0,24u);
 tl_st_u32((u8*)v6,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v17,tl_u32_to_i32((u32)5u));
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v17,4u);
L3:;
L1:;
 tl_memcpy(__ret,(u8*)v6,24u);
 return;
}
/* <std::os::time::Timespec as Default>::default */
void tl_std_os_time__default__b817d193(u8 *__ret){
 u64 v0[2];
 memset((u8*)v0,0,16u);
 tl_st_i64((u8*)v0,tl_u64_to_i64(0UL));
 tl_st_i64(tl_ptr_add((u8*)v0,8UL),tl_u64_to_i64(0UL));
 tl_memcpy(__ret,(u8*)v0,16u);
 return;
}
/* std::os::time::monotonic_ns */
void tl_std_os_time__monotonic_ns(u8 *__ret){
 u64 v1[3],v2[2],v6[2],v7[2],v8[2];
 tl_std_os_time__clock_gettime((u8*)v1,tl_u32_to_i32((u32)1u));
 if(tl_ld_u32((u8*)v1)==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_memmove(tl_ptr_add((u8*)v2,8UL),tl_ptr_add((u8*)v1,8UL),4u);
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
L0:;
 tl_memmove((u8*)v6,tl_ptr_add((u8*)v1,8UL),16u);
 tl_memmove((u8*)v7,(u8*)v6,16u);
 tl_std_os_time__timespec_to_nanos((u8*)v8,(u8*)v7);
 tl_memcpy(__ret,(u8*)v8,16u);
 return;
}
/* std::os::time::sys_clock_gettime */
i32 tl_std_os_time__sys_clock_gettime(i32 p0, u8 *p1){
 return tl_a64_sys_clock_gettime(p0, (void *)p1);
}
/* std::os::time::timespec_to_nanos */
void tl_std_os_time__timespec_to_nanos(u8 *__ret, const u8 *p0){
 u8 v1=0,v2=0;
 u32 v31=0;
 u64 v10=0,v17=0,v19=0,v24=0,v33=0;
 u64 v0[2],v13[2],v16[1],v22[2],v25[2],v28[1],v29[2],v30[2],v37[1];
 tl_memcpy(v0,p0,16u);
 if((((u8)((tl_ld_i64((u8*)v0))<(tl_u64_to_i64(0UL))?1u:0u)))!=0u) goto L2;
 v2=((u8)((tl_ld_i64(tl_ptr_add((u8*)v0,8UL)))<(tl_u64_to_i64(0UL))?1u:0u));
 goto L3;
L2:;
 v2=(u8)1u;
L3:;
 if((v2)!=0u) goto L4;
 v10=tl_lang_int__cast_unsigned__6c098a96(tl_ld_i64(tl_ptr_add((u8*)v0,8UL)));
 v1=((u8)((v10)>=(1000000000UL)?1u:0u));
 goto L5;
L4:;
 v1=(u8)1u;
L5:;
 if((v1)==0u) goto L0;
 memset((u8*)v13,0,16u);
 tl_st_u32((u8*)v13,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v16,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v13,8UL),(u8*)v16,4u);
 tl_memcpy(__ret,(u8*)v13,16u);
 return;
L0:;
 v17=tl_lang_int__cast_unsigned__6c098a96(tl_ld_i64((u8*)v0));
 v19=tl_lang_int__cast_unsigned__6c098a96(tl_ld_i64(tl_ptr_add((u8*)v0,8UL)));
 tl_std_num__checked_mul__6953b92a((u8*)v22,v17,1000000000UL);
 if(tl_ld_u32((u8*)v22)!=1u) goto L6;
 v24=tl_ld_u64(tl_ptr_add((u8*)v22,8UL));
 goto L7;
L6:;
 memset((u8*)v25,0,16u);
 tl_st_u32((u8*)v25,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v28,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v25,8UL),(u8*)v28,4u);
 tl_memcpy(__ret,(u8*)v25,16u);
 return;
L7:;
 tl_std_num__checked_add__94ff9399((u8*)v29,v24,v19);
 v31=tl_ld_u32((u8*)v29);
 if(v31!=1u) goto L9;
 v33=tl_ld_u64(tl_ptr_add((u8*)v29,8UL));
 memset((u8*)v30,0,16u);
 tl_st_u32((u8*)v30,0u);
 tl_st_u64(tl_ptr_add((u8*)v30,8UL),v33);
 goto L8;
L9:;
 if(v31!=0u) goto L10;
 memset((u8*)v30,0,16u);
 tl_st_u32((u8*)v30,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v37,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v30,8UL),(u8*)v37,4u);
 goto L8;
L10:;
L8:;
 tl_memcpy(__ret,(u8*)v30,16u);
 return;
}
