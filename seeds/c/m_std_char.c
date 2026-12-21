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
extern void tl_a64_trap(u64);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static u8 tl_and_u8(u8 a,u8 b){return (u8)(a&b);}
static u8 tl_or_u8(u8 a,u8 b){return (u8)(a|b);}
static u32 tl_shr_u32(u32 a,u64 s){if(s>=32UL){tl_a64_trap(5UL);}return a>>(s&31UL);}
static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}
extern const u8 tl_r_909a60e7e3a1[];
extern u8 tl_lang_int__truncate__d4560a68(u32 p0);
void tl_std_char__encode_utf8_array__b14d662b(u8 *__ret, u32 p0);

/* <char>::encode_utf8_array */
void tl_std_char__encode_utf8_array__b14d662b(u8 *__ret, u32 p0){
 u8 v10=0,v20=0,v27=0,v40=0,v49=0,v58=0,v69=0,v78=0,v89=0,v98=0;
 u32 v3=0,v19=0,v39=0,v48=0,v68=0,v77=0,v88=0;
 u64 v4=0;
 u64 v1[1],v102[2];
 tl_memcpy((u8*)v1,tl_r_909a60e7e3a1,4u);
 v3=((u32)(((u64)(p0))));
 if((((u8)((v3)<(128u)?1u:0u)))==0u) goto L0;
 v10=tl_lang_int__truncate__d4560a68(v3);
 tl_bounds((u64)(0UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),v10);
 v4=1UL;
 goto L1;
L0:;
 if((((u8)((v3)<(2048u)?1u:0u)))==0u) goto L2;
 v19=tl_shr_u32(v3,(u64)(6u));
 v20=tl_lang_int__truncate__d4560a68(v19);
 tl_bounds((u64)(0UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),tl_or_u8(((u8)192u),v20));
 v27=tl_lang_int__truncate__d4560a68(v3);
 tl_bounds((u64)(1UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(1UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v27,((u8)63u))));
 v4=2UL;
 goto L3;
L2:;
 if((((u8)((v3)<(65536u)?1u:0u)))==0u) goto L4;
 v39=tl_shr_u32(v3,(u64)(12u));
 v40=tl_lang_int__truncate__d4560a68(v39);
 tl_bounds((u64)(0UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),tl_or_u8(((u8)224u),v40));
 v48=tl_shr_u32(v3,(u64)(6u));
 v49=tl_lang_int__truncate__d4560a68(v48);
 tl_bounds((u64)(1UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(1UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v49,((u8)63u))));
 v58=tl_lang_int__truncate__d4560a68(v3);
 tl_bounds((u64)(2UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(2UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v58,((u8)63u))));
 v4=3UL;
 goto L5;
L4:;
 v68=tl_shr_u32(v3,(u64)(18u));
 v69=tl_lang_int__truncate__d4560a68(v68);
 tl_bounds((u64)(0UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(0UL)*1UL),tl_or_u8(((u8)240u),v69));
 v77=tl_shr_u32(v3,(u64)(12u));
 v78=tl_lang_int__truncate__d4560a68(v77);
 tl_bounds((u64)(1UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(1UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v78,((u8)63u))));
 v88=tl_shr_u32(v3,(u64)(6u));
 v89=tl_lang_int__truncate__d4560a68(v88);
 tl_bounds((u64)(2UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(2UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v89,((u8)63u))));
 v98=tl_lang_int__truncate__d4560a68(v3);
 tl_bounds((u64)(3UL),4UL);
 tl_st_u8(tl_ptr_add((u8*)v1,(u64)(3UL)*1UL),tl_or_u8(((u8)128u),tl_and_u8(v98,((u8)63u))));
 v4=4UL;
L5:;
L3:;
L1:;
 memset((u8*)v102,0,16u);
 tl_memmove((u8*)v102,(u8*)v1,4u);
 tl_st_u64(tl_ptr_add((u8*)v102,8UL),v4);
 tl_memcpy(__ret,(u8*)v102,16u);
 return;
}
