/* module: tcb::spec::obj::image */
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
extern void tl_a64_trap(u64);
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
u8 tl_tcb_spec_obj_image__eq__b28b5620(u8 *p0, u8 *p1);

/* <tcb::spec::obj::image::ObjArch as Eq>::eq */
u8 tl_tcb_spec_obj_image__eq__b28b5620(u8 *p0, u8 *p1){
 u8 v5=0;
 u8 *v7=0,*v9=0,*v11=0,*v13=0;
 u64 v2[2];
 memset((u8*)v2,0,16u);
 tl_st_ptr((u8*)v2,p0);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),p1);
 v7=tl_ld_ptr((u8*)v2);
 if(tl_ld_u32(v7)!=0u) goto L3;
 v9=tl_ld_ptr(tl_ptr_add((u8*)v2,8UL));
 if(tl_ld_u32(v9)!=0u) goto L3;
 goto L2;
L3:;
 v11=tl_ld_ptr((u8*)v2);
 if(tl_ld_u32(v11)!=1u) goto L4;
 v13=tl_ld_ptr(tl_ptr_add((u8*)v2,8UL));
 if(tl_ld_u32(v13)!=1u) goto L4;
 goto L2;
L4:;
 goto L1;
L2:;
 v5=(u8)1u;
 goto L0;
L1:;
 v5=(u8)0u;
 goto L0;
 tl_a64_trap(0UL);
L0:;
 return v5;
}
