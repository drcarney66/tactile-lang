/* module: std::char */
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
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static u8 tl_and_u8(u8 a,u8 b){return (u8)(a&b);}
static u8 tl_or_u8(u8 a,u8 b){return (u8)(a|b);}
static u32 tl_shr_u32(u32 a,u32 s){return a>>(s&31u);}
extern const u8 tl_r_909a60e7e3a1[];
extern u8 tl_lang_int__truncate__d4560a68(u32 p0);
void tl_std_char__encode_utf8_array__b14d662b(u8 *__ret, u32 p0);

/* <char>::encode_utf8_array */
void tl_std_char__encode_utf8_array__b14d662b(u8 *__ret, u32 p0){
 u8 v9=0,v20=0,v26=0,v38=0,v46=0,v54=0,v64=0,v72=0,v82=0,v90=0;
 u32 v3=0;
 u64 v11=0;
 u64 v1[1],v95[2];
 tl_memcpy((u8*)v1,tl_r_909a60e7e3a1,4u);
 v3=((u32)(((u64)(p0))));
 if((((u8)((v3)<(128u)?1u:0u)))==0u) goto L0;
 v9=tl_lang_int__truncate__d4560a68(v3);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),v9);
 v11=1UL;
 goto L1;
L0:;
 if((((u8)((v3)<(2048u)?1u:0u)))==0u) goto L2;
 v20=tl_lang_int__truncate__d4560a68(tl_shr_u32(v3,(u32)(6u)));
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),tl_or_u8(((u8)192u),v20));
 v26=tl_lang_int__truncate__d4560a68(v3);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(1UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v26,((u8)63u))));
 v11=2UL;
 goto L3;
L2:;
 if((((u8)((v3)<(65536u)?1u:0u)))==0u) goto L4;
 v38=tl_lang_int__truncate__d4560a68(tl_shr_u32(v3,(u32)(12u)));
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),tl_or_u8(((u8)224u),v38));
 v46=tl_lang_int__truncate__d4560a68(tl_shr_u32(v3,(u32)(6u)));
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(1UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v46,((u8)63u))));
 v54=tl_lang_int__truncate__d4560a68(v3);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(2UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v54,((u8)63u))));
 v11=3UL;
 goto L5;
L4:;
 v64=tl_lang_int__truncate__d4560a68(tl_shr_u32(v3,(u32)(18u)));
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),tl_or_u8(((u8)240u),v64));
 v72=tl_lang_int__truncate__d4560a68(tl_shr_u32(v3,(u32)(12u)));
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(1UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v72,((u8)63u))));
 v82=tl_lang_int__truncate__d4560a68(tl_shr_u32(v3,(u32)(6u)));
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(2UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v82,((u8)63u))));
 v90=tl_lang_int__truncate__d4560a68(v3);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(3UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v90,((u8)63u))));
 v11=4UL;
L5:;
L3:;
L1:;
 memset((u8*)v95,0,16u);
 tl_memmove((u8*)v95,(u8*)v1,4u);
 tl_st_u64(tl_ptr_add((u8*)v95,8UL),v11);
 tl_memcpy(__ret,(u8*)v95,16u);
 return;
}
