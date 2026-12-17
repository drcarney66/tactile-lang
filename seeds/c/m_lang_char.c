/* module: lang::char */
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
void tl_lang_char__from_u32__f09bc5f8(u8 *__ret, u32 p0);
u8 tl_lang_char__is_valid_u32__9fe5b65b(u32 p0);
u32 tl_lang_char__narrow__bb2086f8(u32 p0);

/* <char>::from_u32 */
void tl_lang_char__from_u32__f09bc5f8(u8 *__ret, u32 p0){
 u64 v1[1];
 if((tl_lang_char__is_valid_u32__9fe5b65b(p0))==0u) goto L0;
 memset((u8*)v1,0,8u);
 tl_st_u32((u8*)v1,1u);
 tl_st_u32(tl_ptr_add((u8*)v1,4UL),tl_lang_char__narrow__bb2086f8(p0));
 goto L1;
L0:;
 memset((u8*)v1,0,8u);
 tl_st_u32((u8*)v1,0u);
L1:;
 tl_memcpy(__ret,(u8*)v1,8u);
 return;
}
/* <char>::is_valid_u32 */
u8 tl_lang_char__is_valid_u32__9fe5b65b(u32 p0){
 u8 v1=0,v4=0;
 if((((u8)((p0)<=(1114111u)?1u:0u)))==0u) goto L0;
 if((((u8)((p0)<(55296u)?1u:0u)))!=0u) goto L2;
 v4=((u8)((p0)>(57343u)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 v1=v4;
 goto L1;
L0:;
 v1=(u8)0u;
L1:;
 return v1;
}
/* <char>::narrow */
u32 tl_lang_char__narrow__bb2086f8(u32 p0){
 return (u32)(((u64)(p0)));
}
