/* module: std::os::fs */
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
extern void *memmove(void *, const void *, tl_usize);
extern void *memset(void *, int, tl_usize);
extern u32 tl_a64_fail_is_active(void);
extern i32 tl_a64_rt_mkdirat(i32, const u8 *, u32);
extern tl_isize tl_a64_rt_readdir(const u8 *, u8 *, tl_usize);
extern i32 tl_a64_sys_fstat(i32, u8 *);
extern i32 tl_a64_sys_openat(i32, const u8 *, u32, u32);
extern void tl_a64_trap(u64);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static int tl_memcmp(const void *a, const void *b, tl_usize n){return n>0UL?memcmp(a,b,n):0;}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_i64(u8 *p, i64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
static void tl_st_fn(u8 *p, tl_fn_ptr v){memcpy(p,&v,sizeof(tl_fn_ptr));}
static i32 tl_u32_to_i32(u32 u){i32 r;memcpy(&r,&u,4);return r;}
static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}
static u32 tl_and_u32(u32 a,u32 b){return a&b;}
static u32 tl_or_u32(u32 a,u32 b){return a|b;}
static u32 tl_shl_u32(u32 a,u64 s){if(s>=32UL){tl_a64_trap(5UL);}return a<<(s&31UL);}
static i32 tl_neg_i32(i32 a){if(a==(-2147483647-1)){tl_a64_trap(5UL);return 0;}return (i32)(-a);}
static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static u64 tl_sub_u64(u64 a,u64 b){if(a<b){tl_a64_trap(5UL);}return a-b;}
static u64 tl_mul_u64(u64 a,u64 b){if(((a|b)>>32)!=0UL&&a!=0UL&&b>18446744073709551615UL/a){tl_a64_trap(5UL);}return a*b;}
static u64 tl_div_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a/b;}
static u64 tl_or_u64(u64 a,u64 b){return a|b;}
static u64 tl_shl_u64(u64 a,u64 s){if(s>=64UL){tl_a64_trap(5UL);}return a<<(s&63UL);}
static u64 tl_wadd_u64(u64 a,u64 b){return a+b;}
static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}
static u8 tl_str_eq(const u8 *a,const u8 *b){u64 la=tl_ld_u64(a+8),lb=tl_ld_u64(b+8);if(la!=lb)return 0u;if(la==0UL)return 1u;return tl_memcmp(tl_ld_ptr(a),tl_ld_ptr(b),(tl_usize)la)==0?1u:0u;}
extern const u8 tl_r_daf5f94bf7a4[],tl_r_e9754a34c707[];
extern u8 tl_compiler_driver_c_lower__str_lt(const u8 *p0, const u8 *p1);
extern void tl_lang_array__as_slice__e602ad9c(u8 *__ret, u8 *p0);
extern void tl_lang_array__splat__519f4087(u8 *__ret, u8 p0);
extern void tl_lang_array__splat__6930940b(u8 *__ret, u8 p0);
extern i64 tl_lang_int__cast_signed__2a90f52b(u64 p0);
extern u64 tl_lang_int__cast_unsigned__6c098a96(i64 p0);
extern u64 tl_lang_int__narrow__e67241dd(i64 p0);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
extern void tl_lang_slice__sub_slice__28e88e8c(u8 *__ret, const u8 *p0, u64 p1, u64 p2);
extern void tl_lang_str__as_bytes__21a51809(u8 *__ret, const u8 *p0);
extern u64 tl_std_alloc_hashmap__len__ed86fca8(u8 *p0);
extern void tl_std_alloc_string__as_str__cd2c67dd(u8 *__ret, u8 *p0);
extern void tl_std_alloc_string__from_utf8__1e65ae45(u8 *__ret, const u8 *p0);
extern u8 * tl_std_alloc_vec__as_ptr__130f2e9d(u8 *p0);
extern void tl_std_alloc_vec__as_slice__0fc2f43a(u8 *__ret, u8 *p0);
extern void tl_std_alloc_vec__extend_from_slice__76c92a68(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__filled__112787ff(u8 *__ret, u64 p0, u8 p1);
extern void tl_std_alloc_vec__new__035834f2(u8 *__ret);
extern void tl_std_alloc_vec__new__3424ebb3(u8 *__ret);
extern void tl_std_alloc_vec__push__03f332be(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__69816026(u8 *p0, u8 p1);
extern void tl_std_alloc_vec__swap__f31d6062(u8 *p0, u64 p1, u64 p2);
extern i64 tl_std_alloc_vec__update_slice__1fbabe96(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__with_capacity__08689df3(u8 *__ret, u64 p0);
extern void tl_std_array__update_slice__f2f650ff(u8 *__ret, u8 *p0, const u8 *p1);
extern i32 tl_std_os_io__as_raw__a020e599(u8 *p0);
extern void tl_std_os_io__close(u8 *__ret, const u8 *p0);
extern void tl_std_os_io__from_errno__8909b791(u8 *__ret, i32 p0);
extern void tl_std_os_io__from_neg_i32__a129ec76(u8 *__ret, i32 p0);
extern void tl_std_os_io__from_neg_isize__ec26ccee(u8 *__ret, i64 p0);
extern u8 tl_std_os_io__is_interrupted__ee3d20c9(u8 *p0);
extern void tl_std_os_io__read(u8 *__ret, const u8 *p0, const u8 *p1);
extern void tl_std_os_io__write_all(u8 *__ret, const u8 *p0, const u8 *p1);
void tl_std_os_fs__close(u8 *__ret, const u8 *p0);
void tl_std_os_fs__create_dir_all(u8 *__ret, const u8 *p0);
void tl_std_os_fs__create_trunc__39112376(u8 *__ret);
void tl_std_os_fs__decode_neg_i32_err(u8 *__ret, i32 p0);
void tl_std_os_fs__decode_neg_isize_err(u8 *__ret, i64 p0);
u32 tl_std_os_fs__decode_raw_stat_mode(u8 *p0);
void tl_std_os_fs__default__d3b9ff01(u8 *__ret);
u8 tl_std_os_fs__exists(const u8 *p0);
i32 tl_std_os_fs__ffi_mkdirat(i32 p0, u8 *p1, u32 p2);
i64 tl_std_os_fs__ffi_rt_readdir(u8 *p0, const u8 *p1);
void tl_std_os_fs__fstat(u8 *__ret, const u8 *p0);
void tl_std_os_fs__make_c_path(u8 *__ret, const u8 *p0);
void tl_std_os_fs__open(u8 *__ret, const u8 *p0);
void tl_std_os_fs__open_with(u8 *__ret, const u8 *p0, const u8 *p1, u32 p2);
void tl_std_os_fs__read(u8 *__ret, const u8 *p0);
void tl_std_os_fs__read_dir_entries(u8 *__ret, const u8 *p0);
static i64 tl_std_os_fs__read_dir_entries__cl0(u8 *p0, const u8 *p1);
void tl_std_os_fs__read_only__ae7abaac(u8 *__ret);
void tl_std_os_fs__read_to_end(u8 *__ret, const u8 *p0);
static void tl_std_os_fs__read_to_end__cl0(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_os_fs__read_to_string(u8 *__ret, const u8 *p0);
u32 tl_std_os_fs__read_u32_le(u8 *p0, u64 p1);
u64 tl_std_os_fs__read_u64_le(u8 *p0, u64 p1);
void tl_std_os_fs__sift_down_dir_entries(u8 *p0, u64 p1, u64 p2);
void tl_std_os_fs__sort_dir_entries(u8 *p0);
i32 tl_std_os_fs__sys_fstat(i32 p0, u8 *p1);
i32 tl_std_os_fs__sys_openat(i32 p0, u8 *p1, u32 p2, u32 p3);
void tl_std_os_fs__write(u8 *__ret, const u8 *p0, const u8 *p1);

/* std::os::fs::close */
void tl_std_os_fs__close(u8 *__ret, const u8 *p0){
 u64 v0[1],v1[1];
 tl_memcpy(v0,p0,4u);
 tl_std_os_io__close((u8*)v1,(u8*)v0);
 tl_memcpy(__ret,(u8*)v1,8u);
 return;
}
/* std::os::fs::create_dir_all */
void tl_std_os_fs__create_dir_all(u8 *__ret, const u8 *p0){
 u32 v61=0,v67=0;
 i32 v54=0,v58=0;
 u64 v3=0,v14=0,v16=0,v19=0,v27=0,v31=0;
 u8 *v21=0,*v33=0,*v51=0;
 u64 v0[2],v1[2],v2[2],v6[1],v7[1],v8[4],v9[1],v13[3],v39[2],v40[2],v41[4],v42[1];
 u64 v46[3],v47[3],v60[1],v63[1],v64[5],v65[5],v66[1],v69[4],v73[1],v74[1],v77[1],v78[1];
 u64 v81[1],v82[1],v84[1],v85[1],v87[1],v88[1];
 tl_memcpy(v0,p0,16u);
 tl_lang_str__as_bytes__21a51809((u8*)v1,(u8*)v0);
 tl_memmove((u8*)v2,(u8*)v1,16u);
 v3=tl_lang_slice__len__1de54fcb((u8*)v2);
 if((((u8)((v3)==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v6,0,4u);
 tl_st_u32((u8*)v6,0u);
 tl_memmove((u8*)v7,(u8*)v6,4u);
 memset(tl_ptr_add((u8*)v7,4UL),0,4u);
 tl_memcpy(__ret,(u8*)v7,8u);
 return;
L0:;
 tl_std_os_fs__make_c_path((u8*)v8,(u8*)v2);
 if(tl_ld_u32((u8*)v8)==0u) goto L2;
 memset((u8*)v9,0,8u);
 tl_st_u32((u8*)v9,1u);
 tl_memmove(tl_ptr_add((u8*)v9,4UL),tl_ptr_add((u8*)v8,8UL),4u);
 tl_memcpy(__ret,(u8*)v9,8u);
 return;
L2:;
 tl_memmove((u8*)v13,tl_ptr_add((u8*)v8,8UL),24u);
 v14=0UL;
L3:;
 v16=tl_lang_slice__len__1de54fcb((u8*)v2);
 if((((u8)((v14)<(v16)?1u:0u)))==0u) goto L4;
L5:;
 v19=tl_lang_slice__len__1de54fcb((u8*)v2);
 if((((u8)((v14)<(v19)?1u:0u)))==0u) goto L6;
 v21=tl_ld_ptr((u8*)v2);
 tl_bounds((u64)(v14),tl_ld_u64((u8*)v2+8));
 if((((u8)((tl_ld_u8(tl_ptr_add(v21,(u64)(v14)*1UL)))==(((u8)47u))?1u:0u)))==0u) goto L6;
 v14=tl_add_u64(v14,1UL);
 goto L5;
L6:;
 v27=tl_lang_slice__len__1de54fcb((u8*)v2);
 if((((u8)((v14)>=(v27)?1u:0u)))==0u) goto L7;
 goto L4;
 goto L8;
L7:;
L8:;
 v14=tl_add_u64(v14,1UL);
L9:;
 v31=tl_lang_slice__len__1de54fcb((u8*)v2);
 if((((u8)((v14)<(v31)?1u:0u)))==0u) goto L10;
 v33=tl_ld_ptr((u8*)v2);
 tl_bounds((u64)(v14),tl_ld_u64((u8*)v2+8));
 if((((u8)((tl_ld_u8(tl_ptr_add(v33,(u64)(v14)*1UL)))!=(((u8)47u))?1u:0u)))==0u) goto L10;
 v14=tl_add_u64(v14,1UL);
 goto L9;
L10:;
 tl_lang_slice__sub_slice__28e88e8c((u8*)v39,(u8*)v2,0UL,v14);
 tl_memmove((u8*)v40,(u8*)v39,16u);
 tl_std_os_fs__make_c_path((u8*)v41,(u8*)v40);
 if(tl_ld_u32((u8*)v41)==0u) goto L11;
 memset((u8*)v42,0,8u);
 tl_st_u32((u8*)v42,1u);
 tl_memmove(tl_ptr_add((u8*)v42,4UL),tl_ptr_add((u8*)v41,8UL),4u);
 tl_memcpy(__ret,(u8*)v42,8u);
 return;
L11:;
 tl_memmove((u8*)v46,tl_ptr_add((u8*)v41,8UL),24u);
 tl_memmove((u8*)v47,(u8*)v46,24u);
 v51=tl_std_alloc_vec__as_ptr__130f2e9d((u8*)v47);
 v54=tl_std_os_fs__ffi_mkdirat(tl_u32_to_i32((u32)4294967196u),v51,493u);
 if((((u8)((v54)==(tl_u32_to_i32((u32)0u))?1u:0u)))==0u) goto L12;
 goto L3;
 goto L13;
L12:;
L13:;
 v58=tl_neg_i32(tl_u32_to_i32((u32)17u));
 if((((u8)((v54)==(v58)?1u:0u)))==0u) goto L14;
 tl_std_os_fs__open((u8*)v60,(u8*)v40);
 v61=tl_ld_u32((u8*)v60);
 if(v61!=0u) goto L17;
 tl_memmove((u8*)v63,tl_ptr_add((u8*)v60,4UL),4u);
 tl_std_os_fs__fstat((u8*)v64,(u8*)v63);
 tl_memmove((u8*)v65,(u8*)v64,40u);
 tl_std_os_fs__close((u8*)v66,(u8*)v63);
 v67=tl_ld_u32((u8*)v65);
 if(v67!=0u) goto L19;
 tl_memmove((u8*)v69,tl_ptr_add((u8*)v65,8UL),32u);
 if((((u8)((tl_ld_u8(tl_ptr_add((u8*)v69,13UL)))==0u?1u:0u)))==0u) goto L20;
 tl_std_os_io__from_errno__8909b791((u8*)v73,tl_u32_to_i32((u32)17u));
 memset((u8*)v74,0,8u);
 tl_st_u32((u8*)v74,1u);
 tl_memmove(tl_ptr_add((u8*)v74,4UL),(u8*)v73,4u);
 tl_memcpy(__ret,(u8*)v74,8u);
 return;
L20:;
 goto L18;
L19:;
 if(v67!=1u) goto L22;
 tl_memmove((u8*)v77,tl_ptr_add((u8*)v65,8UL),4u);
 memset((u8*)v78,0,8u);
 tl_st_u32((u8*)v78,1u);
 tl_memmove(tl_ptr_add((u8*)v78,4UL),(u8*)v77,4u);
 tl_memcpy(__ret,(u8*)v78,8u);
 return;
L22:;
L18:;
 goto L16;
L17:;
 if(v61!=1u) goto L23;
 tl_memmove((u8*)v81,tl_ptr_add((u8*)v60,4UL),4u);
 memset((u8*)v82,0,8u);
 tl_st_u32((u8*)v82,1u);
 tl_memmove(tl_ptr_add((u8*)v82,4UL),(u8*)v81,4u);
 tl_memcpy(__ret,(u8*)v82,8u);
 return;
L23:;
L16:;
 goto L15;
L14:;
 tl_std_os_fs__decode_neg_i32_err((u8*)v84,v54);
 memset((u8*)v85,0,8u);
 tl_st_u32((u8*)v85,1u);
 tl_memmove(tl_ptr_add((u8*)v85,4UL),(u8*)v84,4u);
 tl_memcpy(__ret,(u8*)v85,8u);
 return;
L15:;
 goto L3;
L4:;
 memset((u8*)v87,0,4u);
 tl_st_u32((u8*)v87,0u);
 tl_memmove((u8*)v88,(u8*)v87,4u);
 memset(tl_ptr_add((u8*)v88,4UL),0,4u);
 tl_memcpy(__ret,(u8*)v88,8u);
 return;
}
/* <std::os::fs::OpenFlags>::create_trunc */
void tl_std_os_fs__create_trunc__39112376(u8 *__ret){
 u64 v0[1];
 memset((u8*)v0,0,4u);
 tl_st_u32((u8*)v0,tl_or_u32(tl_or_u32(tl_or_u32(1u,64u),512u),524288u));
 tl_memcpy(__ret,(u8*)v0,4u);
 return;
}
/* std::os::fs::decode_neg_i32_err */
void tl_std_os_fs__decode_neg_i32_err(u8 *__ret, i32 p0){
 u64 v1[1],v4[1],v6[1];
 if((((u8)((p0)>=(tl_u32_to_i32((u32)4294963201u))?1u:0u)))==0u) goto L0;
 tl_std_os_io__from_neg_i32__a129ec76((u8*)v4,p0);
 tl_memmove((u8*)v1,(u8*)v4,4u);
 goto L1;
L0:;
 tl_std_os_io__from_errno__8909b791((u8*)v6,tl_u32_to_i32((u32)5u));
 tl_memmove((u8*)v1,(u8*)v6,4u);
L1:;
 tl_memcpy(__ret,(u8*)v1,4u);
 return;
}
/* std::os::fs::decode_neg_isize_err */
void tl_std_os_fs__decode_neg_isize_err(u8 *__ret, i64 p0){
 u64 v1[1],v4[1],v6[1];
 if((((u8)((p0)>=(tl_u64_to_i64(18446744073709547521UL))?1u:0u)))==0u) goto L0;
 tl_std_os_io__from_neg_isize__ec26ccee((u8*)v4,p0);
 tl_memmove((u8*)v1,(u8*)v4,4u);
 goto L1;
L0:;
 tl_std_os_io__from_errno__8909b791((u8*)v6,tl_u32_to_i32((u32)5u));
 tl_memmove((u8*)v1,(u8*)v6,4u);
L1:;
 tl_memcpy(__ret,(u8*)v1,4u);
 return;
}
/* std::os::fs::decode_raw_stat_mode */
u32 tl_std_os_fs__decode_raw_stat_mode(u8 *p0){
 return tl_std_os_fs__read_u32_le(p0,24UL);
}
/* <std::os::fs::RawStat as Default>::default */
void tl_std_os_fs__default__d3b9ff01(u8 *__ret){
 u64 v0[18],v3[18];
 memset((u8*)v0,0,144u);
 tl_lang_array__splat__519f4087((u8*)v3,((u8)0u));
 tl_memmove((u8*)v0,(u8*)v3,144u);
 tl_memcpy(__ret,(u8*)v0,144u);
 return;
}
/* std::os::fs::exists */
u8 tl_std_os_fs__exists(const u8 *p0){
 u8 v3=0;
 u32 v4=0;
 u64 v0[2],v1[2],v2[1],v6[1],v7[1];
 tl_memcpy(v0,p0,16u);
 tl_lang_str__as_bytes__21a51809((u8*)v1,(u8*)v0);
 tl_std_os_fs__open((u8*)v2,(u8*)v1);
 v4=tl_ld_u32((u8*)v2);
 if(v4!=0u) goto L1;
 tl_memmove((u8*)v6,tl_ptr_add((u8*)v2,4UL),4u);
 tl_std_os_fs__close((u8*)v7,(u8*)v6);
 v3=(u8)1u;
 goto L0;
L1:;
 if(v4!=1u) goto L2;
 (void)(tl_ptr_add((u8*)v2,4UL));
 v3=(u8)0u;
 goto L0;
L2:;
 tl_a64_trap(0UL);
L0:;
 return v3;
}
/* std::os::fs::ffi_mkdirat */
i32 tl_std_os_fs__ffi_mkdirat(i32 p0, u8 *p1, u32 p2){
 return tl_a64_rt_mkdirat(p0, p1, p2);
}
/* std::os::fs::ffi_rt_readdir */
i64 tl_std_os_fs__ffi_rt_readdir(u8 *p0, const u8 *p1){
 return (i64)tl_a64_rt_readdir(p0, tl_ld_ptr(p1), (tl_usize)tl_ld_u64(p1 + 8));
}
/* std::os::fs::fstat */
void tl_std_os_fs__fstat(u8 *__ret, const u8 *p0){
 u32 v16=0;
 i32 v4=0,v7=0;
 u64 v21=0,v25=0,v31=0;
 i64 v27=0,v33=0;
 u8 *v35=0;
 u64 v0[1],v1[18],v2[18],v10[5],v12[1],v34[5];
 tl_memcpy(v0,p0,4u);
 tl_std_os_fs__default__d3b9ff01((u8*)v1);
 tl_memmove((u8*)v2,(u8*)v1,144u);
 v4=tl_std_os_io__as_raw__a020e599((u8*)v0);
 v7=tl_std_os_fs__sys_fstat(v4,(u8*)v2);
 if((((u8)((v7)<(tl_u32_to_i32((u32)0u))?1u:0u)))==0u) goto L0;
 memset((u8*)v10,0,40u);
 tl_st_u32((u8*)v10,1u);
 tl_std_os_fs__decode_neg_i32_err((u8*)v12,v7);
 tl_memmove(tl_ptr_add((u8*)v10,8UL),(u8*)v12,4u);
 tl_memcpy(__ret,(u8*)v10,40u);
 return;
L0:;
 v16=tl_std_os_fs__decode_raw_stat_mode((u8*)v2);
 v21=tl_std_os_fs__read_u64_le((u8*)v2,48UL);
 v25=tl_std_os_fs__read_u64_le((u8*)v2,88UL);
 v27=tl_lang_int__cast_signed__2a90f52b(v25);
 v31=tl_std_os_fs__read_u64_le((u8*)v2,96UL);
 v33=tl_lang_int__cast_signed__2a90f52b(v31);
 memset((u8*)v34,0,40u);
 tl_st_u32((u8*)v34,0u);
 v35=tl_ptr_add((u8*)v34,8UL);
 memset(v35,0,32u);
 tl_st_u64(v35,v21);
 tl_st_u32(tl_ptr_add(v35,8UL),v16);
 tl_st_u8(tl_ptr_add(v35,12UL),(u8)((tl_and_u32(v16,61440u))==(32768u)?1u:0u));
 tl_st_u8(tl_ptr_add(v35,13UL),(u8)((tl_and_u32(v16,61440u))==(16384u)?1u:0u));
 tl_st_i64(tl_ptr_add(v35,16UL),v27);
 tl_st_i64(tl_ptr_add(v35,24UL),v33);
 tl_memcpy(__ret,(u8*)v34,40u);
 return;
}
/* std::os::fs::make_c_path */
void tl_std_os_fs__make_c_path(u8 *__ret, const u8 *p0){
 u64 v1=0,v3=0,v10=0,v12=0,v13=0,v22=0,v24=0;
 u8 *v14=0;
 u64 v0[2],v5[4],v8[1],v18[4],v21[1],v25[3],v26[3],v30[4];
 tl_memcpy(v0,p0,16u);
 v1=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 v3=tl_lang_slice__len__1de54fcb((u8*)v0);
 if((((u8)((v3)>=(v1)?1u:0u)))==0u) goto L0;
 memset((u8*)v5,0,32u);
 tl_st_u32((u8*)v5,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v8,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v5,8UL),(u8*)v8,4u);
 tl_memcpy(__ret,(u8*)v5,32u);
 return;
L0:;
 v10=0UL;
 v12=tl_lang_slice__len__1de54fcb((u8*)v0);
L2:;
 if((v10)>=(v12)) goto L4;
 v13=v10;
 v14=tl_ld_ptr((u8*)v0);
 tl_bounds((u64)(v13),tl_ld_u64((u8*)v0+8));
 if((((u8)((tl_ld_u8(tl_ptr_add(v14,(u64)(v13)*1UL)))==(((u8)0u))?1u:0u)))==0u) goto L5;
 memset((u8*)v18,0,32u);
 tl_st_u32((u8*)v18,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v21,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v18,8UL),(u8*)v21,4u);
 tl_memcpy(__ret,(u8*)v18,32u);
 return;
L5:;
 v10=tl_wadd_u64(v10,1UL);
 goto L2;
L4:;
 v22=tl_lang_slice__len__1de54fcb((u8*)v0);
 v24=tl_add_u64(v22,1UL);
 tl_std_alloc_vec__with_capacity__08689df3((u8*)v25,v24);
 tl_memmove((u8*)v26,(u8*)v25,24u);
 tl_std_alloc_vec__extend_from_slice__76c92a68((u8*)v26,(u8*)v0);
 tl_std_alloc_vec__push__69816026((u8*)v26,((u8)0u));
 memset((u8*)v30,0,32u);
 tl_st_u32((u8*)v30,0u);
 tl_memmove(tl_ptr_add((u8*)v30,8UL),(u8*)v26,24u);
 tl_memcpy(__ret,(u8*)v30,32u);
 return;
}
/* std::os::fs::open */
void tl_std_os_fs__open(u8 *__ret, const u8 *p0){
 u64 v0[2],v1[2],v2[1],v4[1];
 tl_memcpy(v0,p0,16u);
 tl_memmove((u8*)v1,(u8*)v0,16u);
 tl_std_os_fs__read_only__ae7abaac((u8*)v2);
 tl_std_os_fs__open_with((u8*)v4,(u8*)v1,(u8*)v2,0u);
 tl_memcpy(__ret,(u8*)v4,8u);
 return;
}
/* std::os::fs::open_with */
void tl_std_os_fs__open_with(u8 *__ret, const u8 *p0, const u8 *p1, u32 p2){
 i32 v16=0;
 u8 *v13=0;
 u64 v0[2],v1[1],v3[4],v4[1],v8[3],v9[3],v17[1],v21[1],v23[1];
 tl_memcpy(v0,p0,16u);
 tl_memcpy(v1,p1,4u);
 tl_std_os_fs__make_c_path((u8*)v3,(u8*)v0);
 if(tl_ld_u32((u8*)v3)==0u) goto L0;
 memset((u8*)v4,0,8u);
 tl_st_u32((u8*)v4,1u);
 tl_memmove(tl_ptr_add((u8*)v4,4UL),tl_ptr_add((u8*)v3,8UL),4u);
 tl_memcpy(__ret,(u8*)v4,8u);
 return;
L0:;
 tl_memmove((u8*)v8,tl_ptr_add((u8*)v3,8UL),24u);
 tl_memmove((u8*)v9,(u8*)v8,24u);
 v13=tl_std_alloc_vec__as_ptr__130f2e9d((u8*)v9);
 v16=tl_std_os_fs__sys_openat(tl_u32_to_i32((u32)4294967196u),v13,tl_ld_u32((u8*)v1),p2);
 if((((u8)((v16)>=(tl_u32_to_i32((u32)0u))?1u:0u)))==0u) goto L1;
 memset((u8*)v17,0,8u);
 tl_st_u32((u8*)v17,0u);
 tl_std_os_io__from_errno__8909b791((u8*)v21,v16);
 tl_memmove(tl_ptr_add((u8*)v17,4UL),(u8*)v21,4u);
 goto L2;
L1:;
 memset((u8*)v17,0,8u);
 tl_st_u32((u8*)v17,1u);
 tl_std_os_fs__decode_neg_i32_err((u8*)v23,v16);
 tl_memmove(tl_ptr_add((u8*)v17,4UL),(u8*)v23,4u);
L2:;
 tl_memcpy(__ret,(u8*)v17,8u);
 return;
}
/* std::os::fs::read */
void tl_std_os_fs__read(u8 *__ret, const u8 *p0){
 u64 v0[2],v1[2],v2[1],v3[4],v7[1],v8[1],v9[4],v10[4],v11[1];
 tl_memcpy(v0,p0,16u);
 tl_lang_str__as_bytes__21a51809((u8*)v1,(u8*)v0);
 tl_std_os_fs__open((u8*)v2,(u8*)v1);
 if(tl_ld_u32((u8*)v2)==0u) goto L0;
 memset((u8*)v3,0,32u);
 tl_st_u32((u8*)v3,1u);
 tl_memmove(tl_ptr_add((u8*)v3,8UL),tl_ptr_add((u8*)v2,4UL),4u);
 tl_memcpy(__ret,(u8*)v3,32u);
 return;
L0:;
 tl_memmove((u8*)v7,tl_ptr_add((u8*)v2,4UL),4u);
 tl_memmove((u8*)v8,(u8*)v7,4u);
 tl_std_os_fs__read_to_end((u8*)v10,(u8*)v8);
 tl_memmove((u8*)v9,(u8*)v10,32u);
 tl_std_os_fs__close((u8*)v11,(u8*)v8);
 tl_memcpy(__ret,(u8*)v9,32u);
 return;
}
/* std::os::fs::read_dir_entries */
void tl_std_os_fs__read_dir_entries(u8 *__ret, const u8 *p0){
 u8 v33=0,v36=0;
 u32 v62=0;
 u64 v9=0,v11=0,v13=0,v26=0,v29=0,v38=0,v45=0,v57=0;
 i64 v22=0;
 u8 *v31=0,*v40=0,*v47=0;
 u64 v0[2],v1[2],v2[4],v3[4],v7[3],v8[3],v16[3],v17[3],v18[1],v19[2],v27[3],v28[3];
 u64 v54[2],v55[2],v56[2],v58[3],v59[3],v61[7],v64[3],v65[3],v67[4],v70[1],v71[3],v73[2];
 u64 v74[2],v77[2],v78[2],v80[4],v85[4],v93[4],v95[1],v96[4],v99[1];
 tl_memcpy(v0,p0,16u);
 tl_lang_str__as_bytes__21a51809((u8*)v1,(u8*)v0);
 tl_std_os_fs__make_c_path((u8*)v2,(u8*)v1);
 if(tl_ld_u32((u8*)v2)==0u) goto L0;
 memset((u8*)v3,0,32u);
 tl_st_u32((u8*)v3,1u);
 tl_memmove(tl_ptr_add((u8*)v3,8UL),tl_ptr_add((u8*)v2,8UL),4u);
 tl_memcpy(__ret,(u8*)v3,32u);
 return;
L0:;
 tl_memmove((u8*)v7,tl_ptr_add((u8*)v2,8UL),24u);
 tl_memmove((u8*)v8,(u8*)v7,24u);
 v9=4096UL;
 v11=0UL;
 v13=13UL;
L1:;
 if((v11)>=(v13)) goto L3;
 tl_std_alloc_vec__filled__112787ff((u8*)v16,v9,((u8)0u));
 tl_memmove((u8*)v17,(u8*)v16,24u);
 tl_st_ptr(tl_ptr_add((u8*)v18,0UL),(u8*)v8);
 tl_st_fn((u8*)v19,(tl_fn_ptr)tl_std_os_fs__read_dir_entries__cl0);
 tl_st_ptr((u8*)v19+8,(u8*)v18);
 v22=tl_std_alloc_vec__update_slice__1fbabe96((u8*)v17,(u8*)v19);
 if((((u8)((v22)>=(tl_u64_to_i64(0UL))?1u:0u)))==0u) goto L4;
 v26=tl_lang_int__narrow__e67241dd(v22);
 tl_std_alloc_vec__new__035834f2((u8*)v27);
 tl_memmove((u8*)v28,(u8*)v27,24u);
 v29=0UL;
L6:;
 if((((u8)((v29)<(v26)?1u:0u)))==0u) goto L7;
 v31=tl_ld_ptr(tl_ptr_add((u8*)v17,0UL));
 tl_bounds((u64)(v29),tl_ld_u64(tl_ptr_add((u8*)v17,16UL)));
 v33=tl_ld_u8(tl_ptr_add(v31,(u64)(v29)*1UL));
 v36=((u8)((v33)==(((u8)68u))?1u:0u));
 v29=tl_add_u64(v29,1UL);
 v38=v29;
L8:;
 if((((u8)((v29)<(v26)?1u:0u)))==0u) goto L9;
 v40=tl_ld_ptr(tl_ptr_add((u8*)v17,0UL));
 tl_bounds((u64)(v29),tl_ld_u64(tl_ptr_add((u8*)v17,16UL)));
 if((((u8)((tl_ld_u8(tl_ptr_add(v40,(u64)(v29)*1UL)))!=(((u8)0u))?1u:0u)))==0u) goto L9;
 v29=tl_add_u64(v29,1UL);
 goto L8;
L9:;
 v45=v29;
 if((((u8)((v29)<(v26)?1u:0u)))==0u) goto L10;
 v47=tl_ld_ptr(tl_ptr_add((u8*)v17,0UL));
 tl_bounds((u64)(v29),tl_ld_u64(tl_ptr_add((u8*)v17,16UL)));
 if((((u8)((tl_ld_u8(tl_ptr_add(v47,(u64)(v29)*1UL)))==(((u8)0u))?1u:0u)))==0u) goto L10;
 v29=tl_add_u64(v29,1UL);
 goto L11;
L10:;
L11:;
 if((((u8)((v45)>(v38)?1u:0u)))==0u) goto L12;
 tl_std_alloc_vec__as_slice__0fc2f43a((u8*)v54,(u8*)v17);
 tl_lang_slice__sub_slice__28e88e8c((u8*)v55,(u8*)v54,v38,v45);
 tl_memmove((u8*)v56,(u8*)v55,16u);
 v57=tl_sub_u64(v45,v38);
 tl_std_alloc_vec__with_capacity__08689df3((u8*)v58,v57);
 tl_memmove((u8*)v59,(u8*)v58,24u);
 tl_std_alloc_vec__extend_from_slice__76c92a68((u8*)v59,(u8*)v56);
 tl_std_alloc_string__from_utf8__1e65ae45((u8*)v61,(u8*)v59);
 v62=tl_ld_u32((u8*)v61);
 if(v62!=0u) goto L15;
 tl_memmove((u8*)v64,tl_ptr_add((u8*)v61,8UL),24u);
 tl_memmove((u8*)v65,(u8*)v64,24u);
 goto L14;
L15:;
 if(v62!=1u) goto L16;
 (void)(tl_ptr_add((u8*)v61,8UL));
 memset((u8*)v67,0,32u);
 tl_st_u32((u8*)v67,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v70,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v67,8UL),(u8*)v70,4u);
 tl_memcpy(__ret,(u8*)v67,32u);
 return;
L16:;
 tl_a64_trap(0UL);
L14:;
 tl_memmove((u8*)v71,(u8*)v65,24u);
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v73,(u8*)v71);
 tl_st_ptr((u8*)v74,(u8*)(tl_usize)tl_r_daf5f94bf7a4);
 tl_st_u64((u8*)v74+8,1UL);
 if((((u8)(tl_str_eq((u8*)v73,(u8*)v74)==0u?1u:0u)))==0u) goto L17;
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v77,(u8*)v71);
 tl_st_ptr((u8*)v78,(u8*)(tl_usize)tl_r_e9754a34c707);
 tl_st_u64((u8*)v78+8,2UL);
 if((((u8)(tl_str_eq((u8*)v77,(u8*)v78)==0u?1u:0u)))==0u) goto L17;
 memset((u8*)v80,0,32u);
 tl_memmove((u8*)v80,(u8*)v71,24u);
 tl_st_u8(tl_ptr_add((u8*)v80,24UL),v36);
 tl_std_alloc_vec__push__03f332be((u8*)v28,(u8*)v80);
 goto L18;
L17:;
L18:;
 goto L13;
L12:;
L13:;
 goto L6;
L7:;
 tl_std_os_fs__sort_dir_entries((u8*)v28);
 memset((u8*)v85,0,32u);
 tl_st_u32((u8*)v85,0u);
 tl_memmove(tl_ptr_add((u8*)v85,8UL),(u8*)v28,24u);
 tl_memcpy(__ret,(u8*)v85,32u);
 return;
L4:;
 if((((u8)((v22)==(tl_u64_to_i64(18446744073709551582UL))?1u:0u)))==0u) goto L19;
 if((((u8)((v9)<=(8388608UL)?1u:0u)))==0u) goto L19;
 v9=tl_mul_u64(v9,2UL);
 goto L20;
L19:;
 memset((u8*)v93,0,32u);
 tl_st_u32((u8*)v93,1u);
 tl_std_os_fs__decode_neg_isize_err((u8*)v95,v22);
 tl_memmove(tl_ptr_add((u8*)v93,8UL),(u8*)v95,4u);
 tl_memcpy(__ret,(u8*)v93,32u);
 return;
L20:;
 v11=tl_wadd_u64(v11,1UL);
 goto L1;
L3:;
 memset((u8*)v96,0,32u);
 tl_st_u32((u8*)v96,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v99,tl_u32_to_i32((u32)5u));
 tl_memmove(tl_ptr_add((u8*)v96,8UL),(u8*)v99,4u);
 tl_memcpy(__ret,(u8*)v96,32u);
 return;
}
/* tl_std_os_fs__read_dir_entries__cl0 */
static i64 tl_std_os_fs__read_dir_entries__cl0(u8 *p0, const u8 *p1){
 i64 v5=0;
 u8 *v0=0,*v4=0;
 u64 v1[2],v2[2];
 v0=tl_ld_ptr(tl_ptr_add(p0,0UL));
 tl_memcpy(v1,p1,16u);
 tl_memmove((u8*)v2,(u8*)v1,16u);
 v4=tl_std_alloc_vec__as_ptr__130f2e9d(v0);
 if(tl_a64_fail_is_active()) goto L0;
 v5=tl_std_os_fs__ffi_rt_readdir(v4,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return v5;
L0:;
 return 0;
}
/* <std::os::fs::OpenFlags>::read_only */
void tl_std_os_fs__read_only__ae7abaac(u8 *__ret){
 u64 v0[1];
 memset((u8*)v0,0,4u);
 tl_st_u32((u8*)v0,tl_or_u32(0u,524288u));
 tl_memcpy(__ret,(u8*)v0,4u);
 return;
}
/* std::os::fs::read_to_end */
void tl_std_os_fs__read_to_end(u8 *__ret, const u8 *p0){
 u32 v13=0;
 u64 v1=0,v16=0,v20=0,v21=0;
 u64 v0[1],v3[3],v4[3],v5[512],v7[512],v8[1],v9[2],v11[2],v12[2],v23[4],v26[1],v28[2];
 u64 v30[2],v33[1],v36[4],v38[4];
 tl_memcpy(v0,p0,4u);
 v1=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 tl_std_alloc_vec__new__3424ebb3((u8*)v3);
 tl_memmove((u8*)v4,(u8*)v3,24u);
 tl_lang_array__splat__6930940b((u8*)v7,((u8)0u));
 tl_memmove((u8*)v5,(u8*)v7,4096u);
L0:;
 tl_st_ptr(tl_ptr_add((u8*)v8,0UL),(u8*)v0);
 tl_st_fn((u8*)v9,(tl_fn_ptr)tl_std_os_fs__read_to_end__cl0);
 tl_st_ptr((u8*)v9+8,(u8*)v8);
 tl_std_array__update_slice__f2f650ff((u8*)v11,(u8*)v5,(u8*)v9);
 tl_memmove((u8*)v12,(u8*)v11,16u);
 v13=tl_ld_u32((u8*)v12);
 if(v13!=0u) goto L3;
 if((tl_ld_u64(tl_ptr_add((u8*)v12,8UL)))!=(0UL)) goto L3;
 goto L1;
 goto L2;
L3:;
 if(v13!=0u) goto L4;
 v16=tl_ld_u64(tl_ptr_add((u8*)v12,8UL));
 v20=tl_std_alloc_hashmap__len__ed86fca8((u8*)v4);
 v21=tl_sub_u64(v1,v20);
 if((((u8)((v16)>(v21)?1u:0u)))==0u) goto L5;
 memset((u8*)v23,0,32u);
 tl_st_u32((u8*)v23,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v26,tl_u32_to_i32((u32)12u));
 tl_memmove(tl_ptr_add((u8*)v23,8UL),(u8*)v26,4u);
 tl_memcpy(__ret,(u8*)v23,32u);
 return;
L5:;
 tl_lang_array__as_slice__e602ad9c((u8*)v28,(u8*)v5);
 tl_lang_slice__sub_slice__28e88e8c((u8*)v30,(u8*)v28,0UL,v16);
 tl_std_alloc_vec__extend_from_slice__76c92a68((u8*)v4,(u8*)v30);
 goto L2;
L4:;
 if(v13!=1u) goto L7;
 tl_memmove((u8*)v33,tl_ptr_add((u8*)v12,8UL),4u);
 if((tl_std_os_io__is_interrupted__ee3d20c9((u8*)v33))==0u) goto L8;
 goto L0;
 goto L9;
L8:;
L9:;
 memset((u8*)v36,0,32u);
 tl_st_u32((u8*)v36,1u);
 tl_memmove(tl_ptr_add((u8*)v36,8UL),(u8*)v33,4u);
 tl_memcpy(__ret,(u8*)v36,32u);
 return;
L7:;
L2:;
 goto L0;
L1:;
 memset((u8*)v38,0,32u);
 tl_st_u32((u8*)v38,0u);
 tl_memmove(tl_ptr_add((u8*)v38,8UL),(u8*)v4,24u);
 tl_memcpy(__ret,(u8*)v38,32u);
 return;
}
/* tl_std_os_fs__read_to_end__cl0 */
static void tl_std_os_fs__read_to_end__cl0(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v0=0;
 u64 v1[2],v2[2],v3[2];
 v0=tl_ld_ptr(tl_ptr_add(p0,0UL));
 tl_memcpy(v1,p1,16u);
 tl_memmove((u8*)v2,(u8*)v1,16u);
 tl_std_os_io__read((u8*)v3,v0,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 tl_memcpy(__ret,(u8*)v3,16u);
 return;
L0:;
 return;
}
/* std::os::fs::read_to_string */
void tl_std_os_fs__read_to_string(u8 *__ret, const u8 *p0){
 u32 v10=0;
 u64 v0[2],v1[4],v2[4],v6[3],v7[3],v8[7],v9[4],v12[3],v17[1];
 tl_memcpy(v0,p0,16u);
 tl_std_os_fs__read((u8*)v1,(u8*)v0);
 if(tl_ld_u32((u8*)v1)==0u) goto L0;
 memset((u8*)v2,0,32u);
 tl_st_u32((u8*)v2,1u);
 tl_memmove(tl_ptr_add((u8*)v2,8UL),tl_ptr_add((u8*)v1,8UL),4u);
 tl_memcpy(__ret,(u8*)v2,32u);
 return;
L0:;
 tl_memmove((u8*)v6,tl_ptr_add((u8*)v1,8UL),24u);
 tl_memmove((u8*)v7,(u8*)v6,24u);
 tl_std_alloc_string__from_utf8__1e65ae45((u8*)v8,(u8*)v7);
 v10=tl_ld_u32((u8*)v8);
 if(v10!=0u) goto L2;
 tl_memmove((u8*)v12,tl_ptr_add((u8*)v8,8UL),24u);
 memset((u8*)v9,0,32u);
 tl_st_u32((u8*)v9,0u);
 tl_memmove(tl_ptr_add((u8*)v9,8UL),(u8*)v12,24u);
 goto L1;
L2:;
 if(v10!=1u) goto L3;
 (void)(tl_ptr_add((u8*)v8,8UL));
 memset((u8*)v9,0,32u);
 tl_st_u32((u8*)v9,1u);
 tl_std_os_io__from_errno__8909b791((u8*)v17,tl_u32_to_i32((u32)22u));
 tl_memmove(tl_ptr_add((u8*)v9,8UL),(u8*)v17,4u);
 goto L1;
L3:;
 tl_a64_trap(0UL);
L1:;
 tl_memcpy(__ret,(u8*)v9,32u);
 return;
}
/* std::os::fs::read_u32_le */
u32 tl_std_os_fs__read_u32_le(u8 *p0, u64 p1){
 u32 v2=0,v6=0,v12=0,v14=0,v20=0,v22=0,v28=0;
 u64 v9=0,v17=0,v25=0;
 tl_bounds((u64)(p1),144UL);
 v2=(u32)(((u64)(tl_ld_u8(tl_ptr_add(p0,(u64)(p1)*1UL)))));
 v9=tl_add_u64(p1,1UL);
 tl_bounds((u64)(v9),144UL);
 v12=(u32)(((u64)(tl_ld_u8(tl_ptr_add(p0,(u64)(v9)*1UL)))));
 v6=tl_shl_u32(v12,(u64)(8u));
 v17=tl_add_u64(p1,2UL);
 tl_bounds((u64)(v17),144UL);
 v20=(u32)(((u64)(tl_ld_u8(tl_ptr_add(p0,(u64)(v17)*1UL)))));
 v14=tl_shl_u32(v20,(u64)(16u));
 v25=tl_add_u64(p1,3UL);
 tl_bounds((u64)(v25),144UL);
 v28=(u32)(((u64)(tl_ld_u8(tl_ptr_add(p0,(u64)(v25)*1UL)))));
 v22=tl_shl_u32(v28,(u64)(24u));
 return tl_or_u32(tl_or_u32(tl_or_u32(v2,v6),v14),v22);
}
/* std::os::fs::read_u64_le */
u64 tl_std_os_fs__read_u64_le(u8 *p0, u64 p1){
 u32 v3=0,v7=0;
 u64 v4=0,v6=0;
 v3=tl_std_os_fs__read_u32_le(p0,p1);
 v6=tl_add_u64(p1,4UL);
 v7=tl_std_os_fs__read_u32_le(p0,v6);
 v4=tl_shl_u64(((u64)(v7)),(u64)(32u));
 return tl_or_u64(((u64)(v3)),v4);
}
/* std::os::fs::sift_down_dir_entries */
void tl_std_os_fs__sift_down_dir_entries(u8 *p0, u64 p1, u64 p2){
 u64 v3=0,v5=0,v7=0,v10=0,v13=0,v16=0,v17=0;
 u8 *v18=0,*v19=0,*v25=0,*v26=0,*v33=0,*v34=0,*v40=0,*v41=0;
 u64 v23[2],v24[2],v30[2],v38[2],v39[2],v45[2];
 v3=p1;
L0:;
 v5=tl_mul_u64(v3,2UL);
 v7=tl_add_u64(v5,1UL);
 if((((u8)((v7)<(p2)?1u:0u)))==0u) goto L1;
 v10=tl_mul_u64(v3,2UL);
 v13=tl_add_u64(v10,1UL);
 v16=tl_add_u64(v13,1UL);
 v17=v3;
 v18=p0;
 v19=tl_ld_ptr(tl_ptr_add(v18,0UL));
 tl_bounds((u64)(v17),tl_ld_u64(tl_ptr_add(v18,16UL)));
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v23,tl_ptr_add(v19,(u64)(v17)*32UL));
 tl_memmove((u8*)v24,(u8*)v23,16u);
 v25=p0;
 v26=tl_ld_ptr(tl_ptr_add(v25,0UL));
 tl_bounds((u64)(v13),tl_ld_u64(tl_ptr_add(v25,16UL)));
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v30,tl_ptr_add(v26,(u64)(v13)*32UL));
 if((tl_compiler_driver_c_lower__str_lt((u8*)v24,(u8*)v30))==0u) goto L2;
 v17=v13;
 goto L3;
L2:;
L3:;
 if((((u8)((v16)<(p2)?1u:0u)))==0u) goto L4;
 v33=p0;
 v34=tl_ld_ptr(tl_ptr_add(v33,0UL));
 tl_bounds((u64)(v17),tl_ld_u64(tl_ptr_add(v33,16UL)));
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v38,tl_ptr_add(v34,(u64)(v17)*32UL));
 tl_memmove((u8*)v39,(u8*)v38,16u);
 v40=p0;
 v41=tl_ld_ptr(tl_ptr_add(v40,0UL));
 tl_bounds((u64)(v16),tl_ld_u64(tl_ptr_add(v40,16UL)));
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v45,tl_ptr_add(v41,(u64)(v16)*32UL));
 if((tl_compiler_driver_c_lower__str_lt((u8*)v39,(u8*)v45))==0u) goto L4;
 v17=v16;
 goto L5;
L4:;
L5:;
 if((((u8)((v17)==(v3)?1u:0u)))==0u) goto L6;
 goto L1;
 goto L7;
L6:;
L7:;
 tl_std_alloc_vec__swap__f31d6062(p0,v3,v17);
 v3=v17;
 goto L0;
L1:;
 return;
}
/* std::os::fs::sort_dir_entries */
void tl_std_os_fs__sort_dir_entries(u8 *p0){
 u64 v4=0,v9=0,v13=0;
 v4=tl_std_alloc_hashmap__len__ed86fca8(p0);
 if((((u8)((v4)<=(1UL)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v9=tl_div_u64(v4,2UL);
L2:;
 if((((u8)((v9)>(0UL)?1u:0u)))==0u) goto L3;
 v9=tl_sub_u64(v9,1UL);
 tl_std_os_fs__sift_down_dir_entries(p0,v9,v4);
 goto L2;
L3:;
 v13=v4;
L4:;
 if((((u8)((v13)>(1UL)?1u:0u)))==0u) goto L5;
 v13=tl_sub_u64(v13,1UL);
 tl_std_alloc_vec__swap__f31d6062(p0,0UL,v13);
 tl_std_os_fs__sift_down_dir_entries(p0,0UL,v13);
 goto L4;
L5:;
 return;
}
/* std::os::fs::sys_fstat */
i32 tl_std_os_fs__sys_fstat(i32 p0, u8 *p1){
 return tl_a64_sys_fstat(p0, p1);
}
/* std::os::fs::sys_openat */
i32 tl_std_os_fs__sys_openat(i32 p0, u8 *p1, u32 p2, u32 p3){
 return tl_a64_sys_openat(p0, p1, p2, p3);
}
/* std::os::fs::write */
void tl_std_os_fs__write(u8 *__ret, const u8 *p0, const u8 *p1){
 u64 v0[2],v1[2],v2[2],v3[2],v4[1],v6[1],v7[1],v11[1],v12[1],v13[1],v14[1],v15[1];
 tl_memcpy(v0,p0,16u);
 tl_memcpy(v1,p1,16u);
 tl_lang_str__as_bytes__21a51809((u8*)v2,(u8*)v0);
 tl_memmove((u8*)v3,(u8*)v2,16u);
 tl_std_os_fs__create_trunc__39112376((u8*)v4);
 tl_std_os_fs__open_with((u8*)v6,(u8*)v3,(u8*)v4,420u);
 if(tl_ld_u32((u8*)v6)==0u) goto L0;
 memset((u8*)v7,0,8u);
 tl_st_u32((u8*)v7,1u);
 tl_memmove(tl_ptr_add((u8*)v7,4UL),tl_ptr_add((u8*)v6,4UL),4u);
 tl_memcpy(__ret,(u8*)v7,8u);
 return;
L0:;
 tl_memmove((u8*)v11,tl_ptr_add((u8*)v6,4UL),4u);
 tl_memmove((u8*)v12,(u8*)v11,4u);
 tl_std_os_io__write_all((u8*)v13,(u8*)v12,(u8*)v1);
 tl_memmove((u8*)v14,(u8*)v13,8u);
 tl_std_os_fs__close((u8*)v15,(u8*)v12);
 tl_memcpy(__ret,(u8*)v14,8u);
 return;
}
