/* module: lang::option */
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
extern void tl_a64_trap(u64);
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
u8 tl_lang_option__is_none__0a74e094(u8 *p0);
u8 tl_lang_option__is_none__22d96ec7(u8 *p0);
u8 tl_lang_option__is_some__044af5e0(u8 *p0);
u8 tl_lang_option__is_some__19146e19(u8 *p0);

/* <lang::option::Option<std::alloc::arena::Id<compiler::front::parse::TypeAst>>>::is_none<std::alloc::arena::Id<compiler::front::parse::TypeAst>> */
u8 tl_lang_option__is_none__0a74e094(u8 *p0){
 u8 v1=0;
 u32 v3=0;
 u8 *v5=0;
 v3=tl_ld_u32(p0);
 if(v3!=0u) goto L1;
 v1=(u8)1u;
 goto L0;
L1:;
 v5=p0;
 if(v3!=1u) goto L2;
 (void)(tl_ptr_add(v5,4UL));
 v1=(u8)0u;
 goto L0;
L2:;
 tl_a64_trap(0UL);
L0:;
 return v1;
}
/* <lang::option::Option<std::alloc::string::String>>::is_none<std::alloc::string::String> */
u8 tl_lang_option__is_none__22d96ec7(u8 *p0){
 u8 v1=0;
 u32 v3=0;
 u8 *v5=0;
 v3=tl_ld_u32(p0);
 if(v3!=0u) goto L1;
 v1=(u8)1u;
 goto L0;
L1:;
 v5=p0;
 if(v3!=1u) goto L2;
 (void)(tl_ptr_add(v5,8UL));
 v1=(u8)0u;
 goto L0;
L2:;
 tl_a64_trap(0UL);
L0:;
 return v1;
}
/* <lang::option::Option<u64>>::is_some<u64> */
u8 tl_lang_option__is_some__044af5e0(u8 *p0){
 u8 v1=0;
 u32 v3=0;
 u8 *v4=0;
 v3=tl_ld_u32(p0);
 v4=p0;
 if(v3!=1u) goto L1;
 (void)(tl_ptr_add(v4,8UL));
 v1=(u8)1u;
 goto L0;
L1:;
 if(v3!=0u) goto L2;
 v1=(u8)0u;
 goto L0;
L2:;
 tl_a64_trap(0UL);
L0:;
 return v1;
}
/* <lang::option::Option<compiler::front::parse::SelfParamAst>>::is_some<compiler::front::parse::SelfParamAst> */
u8 tl_lang_option__is_some__19146e19(u8 *p0){
 u8 v1=0;
 u32 v3=0;
 u8 *v4=0;
 v3=tl_ld_u32(p0);
 v4=p0;
 if(v3!=1u) goto L1;
 (void)(tl_ptr_add(v4,4UL));
 v1=(u8)1u;
 goto L0;
L1:;
 if(v3!=0u) goto L2;
 v1=(u8)0u;
 goto L0;
L2:;
 tl_a64_trap(0UL);
L0:;
 return v1;
}
