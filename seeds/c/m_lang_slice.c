/* module: lang::slice */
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
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
static u64 tl_add_u64(u64 a,u64 b){return a+b;}
u8 tl_lang_slice__eq__2eea22b7(const u8 *p0, const u8 *p1);
u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
void tl_lang_slice__sub_slice__28e88e8c(u8 *__ret, const u8 *p0, u64 p1, u64 p2);

/* <[u8] as Eq>::eq<u8> */
u8 tl_lang_slice__eq__2eea22b7(const u8 *p0, const u8 *p1){
 u64 v2=0,v3=0,v7=0,v8=0,v9=0,v10=0;
 u8 *v11=0,*v13=0;
 u64 v0[2],v1[2];
 tl_memcpy(v0,p0,16u);
 tl_memcpy(v1,p1,16u);
 v2=tl_lang_slice__len__1de54fcb((u8*)v0);
 v3=tl_lang_slice__len__1de54fcb((u8*)v1);
 if((((u8)((v2)!=(v3)?1u:0u)))==0u) goto L0;
 return ((u8)0u);
L0:;
 v7=tl_lang_slice__len__1de54fcb((u8*)v0);
 v8=0UL;
 v9=v7;
L2:;
 if((v8)>=(v9)) goto L4;
 v10=v8;
 v11=tl_ld_ptr((u8*)v0);
 v13=tl_ld_ptr((u8*)v1);
 if((((u8)((tl_ld_u8(tl_ptr_add(v11,(u64)(v10)*1UL)))!=(tl_ld_u8(tl_ptr_add(v13,(u64)(v10)*1UL)))?1u:0u)))==0u) goto L5;
 return ((u8)0u);
L5:;
 v8=tl_add_u64(v8,1UL);
 goto L2;
L4:;
 return ((u8)1u);
}
/* <[u8]>::len<u8> */
u64 tl_lang_slice__len__1de54fcb(const u8 *p0){
 return tl_ld_u64(p0 + 8);
}
/* <[u8]>::sub_slice<u8> */
void tl_lang_slice__sub_slice__28e88e8c(u8 *__ret, const u8 *p0, u64 p1, u64 p2){
 tl_st_ptr(__ret, tl_ptr_add(tl_ld_ptr(p0), p1 * 1UL));
 tl_st_u64(__ret + 8, p2 - p1);
}
