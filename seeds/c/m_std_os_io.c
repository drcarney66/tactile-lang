/* module: std::os::io */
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
extern i32 tl_a64_sys_close(i32);
extern tl_isize tl_a64_sys_read(i32, u8 *, tl_usize);
extern tl_isize tl_a64_sys_write(i32, const u8 *, tl_usize);
extern void tl_a64_trap(u64);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static i32 tl_ld_i32(const u8 *p){i32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_i32(u8 *p, i32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static i32 tl_u32_to_i32(u32 u){i32 r;memcpy(&r,&u,4);return r;}
static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}
static i32 tl_neg_i32(i32 a){if(a==(-2147483647-1)){tl_a64_trap(5UL);return 0;}return (i32)(-a);}
static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static i64 tl_neg_i64(i64 a){if(a==(-9223372036854775807L-1L)){tl_a64_trap(5UL);return 0;}return (i64)(-a);}
extern i32 tl_lang_int__narrow__c1d8f651(i64 p0);
extern u64 tl_lang_int__narrow__e67241dd(i64 p0);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
extern void tl_lang_slice__sub_slice__28e88e8c(u8 *__ret, const u8 *p0, u64 p1, u64 p2);
i32 tl_std_os_io__as_raw__a020e599(u8 *p0);
void tl_std_os_io__close(u8 *__ret, const u8 *p0);
void tl_std_os_io__from_errno__8909b791(u8 *__ret, i32 p0);
void tl_std_os_io__from_neg_i32__a129ec76(u8 *__ret, i32 p0);
void tl_std_os_io__from_neg_isize__ec26ccee(u8 *__ret, i64 p0);
u8 tl_std_os_io__is_interrupted__ee3d20c9(u8 *p0);
void tl_std_os_io__read(u8 *__ret, const u8 *p0, const u8 *p1);
i32 tl_std_os_io__sys_close(i32 p0);
i64 tl_std_os_io__sys_read(i32 p0, const u8 *p1);
i64 tl_std_os_io__sys_write(i32 p0, const u8 *p1);
void tl_std_os_io__write(u8 *__ret, const u8 *p0, const u8 *p1);
void tl_std_os_io__write_all(u8 *__ret, const u8 *p0, const u8 *p1);

/* <std::os::io::Fd>::as_raw */
i32 tl_std_os_io__as_raw__a020e599(u8 *p0){
 return tl_ld_i32(p0);
}
/* std::os::io::close */
void tl_std_os_io__close(u8 *__ret, const u8 *p0){
 i32 v2=0,v4=0;
 u64 v0[1],v7[1],v10[1],v11[1],v14[1],v15[1],v17[1],v18[1];
 tl_memcpy(v0,p0,4u);
 v2=tl_std_os_io__as_raw__a020e599((u8*)v0);
 v4=tl_std_os_io__sys_close(v2);
 if((((u8)((v4)==(tl_u32_to_i32((u32)0u))?1u:0u)))==0u) goto L0;
 memset((u8*)v7,0,4u);
 tl_st_u32((u8*)v7,0u);
 tl_memmove((u8*)v18,(u8*)v7,4u);
 memset(tl_ptr_add((u8*)v18,4UL),0,4u);
 goto L1;
L0:;
 if((((u8)((v4)>=(tl_u32_to_i32((u32)4294963201u))?1u:0u)))==0u) goto L2;
 tl_std_os_io__from_neg_i32__a129ec76((u8*)v10,v4);
 memset((u8*)v11,0,8u);
 tl_st_u32((u8*)v11,1u);
 tl_memmove(tl_ptr_add((u8*)v11,4UL),(u8*)v10,4u);
 tl_memmove((u8*)v17,(u8*)v11,8u);
 goto L3;
L2:;
 tl_std_os_io__from_errno__8909b791((u8*)v14,tl_u32_to_i32((u32)5u));
 memset((u8*)v15,0,8u);
 tl_st_u32((u8*)v15,1u);
 tl_memmove(tl_ptr_add((u8*)v15,4UL),(u8*)v14,4u);
 tl_memmove((u8*)v17,(u8*)v15,8u);
L3:;
 tl_memmove((u8*)v18,(u8*)v17,8u);
L1:;
 tl_memcpy(__ret,(u8*)v18,8u);
 return;
}
/* <std::os::io::OsError>::from_errno */
void tl_std_os_io__from_errno__8909b791(u8 *__ret, i32 p0){
 u64 v1[1];
 memset((u8*)v1,0,4u);
 tl_st_i32((u8*)v1,p0);
 tl_memcpy(__ret,(u8*)v1,4u);
 return;
}
/* <std::os::io::OsError>::from_neg_i32 */
void tl_std_os_io__from_neg_i32__a129ec76(u8 *__ret, i32 p0){
 u64 v1[1];
 memset((u8*)v1,0,4u);
 tl_st_i32((u8*)v1,tl_neg_i32(p0));
 tl_memcpy(__ret,(u8*)v1,4u);
 return;
}
/* <std::os::io::OsError>::from_neg_isize */
void tl_std_os_io__from_neg_isize__ec26ccee(u8 *__ret, i64 p0){
 i64 v3=0;
 u64 v1[1];
 memset((u8*)v1,0,4u);
 v3=tl_neg_i64(p0);
 tl_st_i32((u8*)v1,tl_lang_int__narrow__c1d8f651(v3));
 tl_memcpy(__ret,(u8*)v1,4u);
 return;
}
/* <std::os::io::OsError>::is_interrupted */
u8 tl_std_os_io__is_interrupted__ee3d20c9(u8 *p0){
 return (u8)((tl_ld_i32(p0))==(tl_u32_to_i32((u32)4u))?1u:0u);
}
/* std::os::io::read */
void tl_std_os_io__read(u8 *__ret, const u8 *p0, const u8 *p1){
 i32 v3=0;
 i64 v5=0;
 u64 v0[1],v1[2],v6[2],v12[1],v15[1];
 tl_memcpy(v0,p0,4u);
 tl_memcpy(v1,p1,16u);
 v3=tl_std_os_io__as_raw__a020e599((u8*)v0);
 v5=tl_std_os_io__sys_read(v3,(u8*)v1);
 if((((u8)((v5)<(tl_u64_to_i64(0UL))?1u:0u)))==0u) goto L0;
 if((((u8)((v5)>=(tl_u64_to_i64(18446744073709547521UL))?1u:0u)))==0u) goto L2;
 memset((u8*)v6,0,16u);
 tl_st_u32((u8*)v6,1u);
 tl_std_os_io__from_neg_isize__ec26ccee((u8*)v12,v5);
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v12,4u);
 goto L3;
L2:;
 memset((u8*)v6,0,16u);
 tl_st_u32((u8*)v6,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v15,tl_u32_to_i32((u32)5u));
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v15,4u);
L3:;
 goto L1;
L0:;
 memset((u8*)v6,0,16u);
 tl_st_u32((u8*)v6,0u);
 tl_st_u64(tl_ptr_add((u8*)v6,8UL),tl_lang_int__narrow__e67241dd(v5));
L1:;
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* std::os::io::sys_close */
i32 tl_std_os_io__sys_close(i32 p0){
 return tl_a64_sys_close(p0);
}
/* std::os::io::sys_read */
i64 tl_std_os_io__sys_read(i32 p0, const u8 *p1){
 return (i64)tl_a64_sys_read(p0, tl_ld_ptr(p1), (tl_usize)tl_ld_u64(p1 + 8));
}
/* std::os::io::sys_write */
i64 tl_std_os_io__sys_write(i32 p0, const u8 *p1){
 return (i64)tl_a64_sys_write(p0, tl_ld_ptr(p1), (tl_usize)tl_ld_u64(p1 + 8));
}
/* std::os::io::write */
void tl_std_os_io__write(u8 *__ret, const u8 *p0, const u8 *p1){
 i32 v3=0;
 i64 v5=0;
 u64 v0[1],v1[2],v6[2],v12[1],v15[1];
 tl_memcpy(v0,p0,4u);
 tl_memcpy(v1,p1,16u);
 v3=tl_std_os_io__as_raw__a020e599((u8*)v0);
 v5=tl_std_os_io__sys_write(v3,(u8*)v1);
 if((((u8)((v5)<(tl_u64_to_i64(0UL))?1u:0u)))==0u) goto L0;
 if((((u8)((v5)>=(tl_u64_to_i64(18446744073709547521UL))?1u:0u)))==0u) goto L2;
 memset((u8*)v6,0,16u);
 tl_st_u32((u8*)v6,1u);
 tl_std_os_io__from_neg_isize__ec26ccee((u8*)v12,v5);
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v12,4u);
 goto L3;
L2:;
 memset((u8*)v6,0,16u);
 tl_st_u32((u8*)v6,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v15,tl_u32_to_i32((u32)5u));
 tl_memmove(tl_ptr_add((u8*)v6,8UL),(u8*)v15,4u);
L3:;
 goto L1;
L0:;
 memset((u8*)v6,0,16u);
 tl_st_u32((u8*)v6,0u);
 tl_st_u64(tl_ptr_add((u8*)v6,8UL),tl_lang_int__narrow__e67241dd(v5));
L1:;
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* std::os::io::write_all */
void tl_std_os_io__write_all(u8 *__ret, const u8 *p0, const u8 *p1){
 u32 v12=0;
 u64 v2=0,v4=0,v8=0,v19=0;
 u64 v0[1],v1[2],v6[1],v9[2],v10[2],v11[2],v15[1],v16[1],v21[1],v24[1],v26[1],v27[1];
 tl_memcpy(v0,p0,4u);
 tl_memcpy(v1,p1,16u);
 v2=0UL;
L0:;
 v4=tl_lang_slice__len__1de54fcb((u8*)v1);
 if((((u8)((v2)<(v4)?1u:0u)))==0u) goto L1;
 tl_memmove((u8*)v6,(u8*)v0,4u);
 tl_memmove((u8*)v9,(u8*)v1,16u);
 v8=tl_lang_slice__len__1de54fcb((u8*)v1);
 tl_lang_slice__sub_slice__28e88e8c((u8*)v10,(u8*)v9,v2,v8);
 tl_std_os_io__write((u8*)v11,(u8*)v6,(u8*)v10);
 v12=tl_ld_u32((u8*)v11);
 if(v12!=0u) goto L3;
 if((tl_ld_u64(tl_ptr_add((u8*)v11,8UL)))!=(0UL)) goto L3;
 tl_std_os_io__from_errno__8909b791((u8*)v15,tl_u32_to_i32((u32)32u));
 memset((u8*)v16,0,8u);
 tl_st_u32((u8*)v16,1u);
 tl_memmove(tl_ptr_add((u8*)v16,4UL),(u8*)v15,4u);
 tl_memcpy(__ret,(u8*)v16,8u);
 return;
L3:;
 if(v12!=0u) goto L4;
 v19=tl_ld_u64(tl_ptr_add((u8*)v11,8UL));
 v2=tl_add_u64(v2,v19);
 goto L2;
L4:;
 if(v12!=1u) goto L5;
 tl_memmove((u8*)v21,tl_ptr_add((u8*)v11,8UL),4u);
 if((tl_std_os_io__is_interrupted__ee3d20c9((u8*)v21))==0u) goto L6;
 goto L0;
 goto L7;
L6:;
L7:;
 memset((u8*)v24,0,8u);
 tl_st_u32((u8*)v24,1u);
 tl_memmove(tl_ptr_add((u8*)v24,4UL),(u8*)v21,4u);
 tl_memcpy(__ret,(u8*)v24,8u);
 return;
L5:;
L2:;
 goto L0;
L1:;
 memset((u8*)v26,0,4u);
 tl_st_u32((u8*)v26,0u);
 tl_memmove((u8*)v27,(u8*)v26,4u);
 memset(tl_ptr_add((u8*)v27,4UL),0,4u);
 tl_memcpy(__ret,(u8*)v27,8u);
 return;
}
