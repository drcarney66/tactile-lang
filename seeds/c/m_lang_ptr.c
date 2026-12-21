/* module: lang::ptr */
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
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static tl_fn_ptr tl_ld_fn(const u8 *p){tl_fn_ptr v;memcpy(&v,p,sizeof(tl_fn_ptr));return v;}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_i32(u8 *p, i32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
extern void tl_lang_array__copy__4f96dbbf(u8 *__ret, u8 *p0);
extern u64 tl_lang_int__copy__2010e18a(u8 *p0);
extern u8 tl_lang_int__copy__af80c049(u8 *p0);
extern u32 tl_lang_int__copy__c1452c4e(u8 *p0);
u8 * tl_lang_ptr__add__00138e4c(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__001dc631(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__02685ef0(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__028b1049(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__041ee0b9(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__0462161a(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__05566e67(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__05e12f38(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__06671c82(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__06879b78(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__08ccd13c(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__0c74ea98(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__0da9d539(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__0ea39022(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__115c4f88(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__12cff264(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__13248446(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__14bffc91(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__15a54cac(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__162b438b(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__16ab136b(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__17927021(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__1b64b083(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__1bb08a74(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__1bb39326(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__1c24f27b(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__1e1e1992(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__21192e89(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__24d7fad2(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__27bdc95a(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__28871510(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__2890d292(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__28eb8098(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__29a4efb7(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__2befa8d3(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__2e79bd5c(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__30fdcc64(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__31f6ee8b(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__368fa8d9(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__42076c21(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__433586a1(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__48c89354(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__48ecb63e(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__4e61f97e(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5799c76f(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5a8a5cc2(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5b2dd781(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5bc55b32(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5bd72d60(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5cac9763(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__5d8b958f(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__62b25703(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__6f1c913a(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__7262eb4f(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__77e8e953(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__7a3d2407(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__821b7aef(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__847a6752(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__855ffce9(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__88de02e3(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__89f3bc03(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__8a488e47(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__91987c0c(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__9d65e9ba(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__a27121e4(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__b8844d5a(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__b8e36956(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__d5653472(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__d8516cf1(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__dfa46a49(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__e3914fc9(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__e3aa4c5b(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__e89ff5ce(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__ef4ed3f9(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__fcdc44ab(u8 *p0, u64 p1);
u8 * tl_lang_ptr__add__ffd2caeb(u8 *p0, u64 p1);
u8 * tl_lang_ptr__cast__0035124f(u8 *p0);
u8 * tl_lang_ptr__dangling_mut__005758dc(void);
u8 * tl_lang_ptr__dangling_mut__023abfb2(void);
u8 * tl_lang_ptr__dangling_mut__8078388a(void);
void tl_lang_ptr__prim_load__02bc3037(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__04bafa94(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__078af87e(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__0d49eb88(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__18e82992(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__1c459a0b(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__223dfb2b(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__2343a884(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__4cb80e23(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__74ad659a(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__7c7f039d(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_load__80063337(u8 *__ret, u8 *p0);
void tl_lang_ptr__prim_store__045cc9c1(u8 *p0, const u8 *p1);
void tl_lang_ptr__prim_store__0c166fb0(u8 *p0, const u8 *p1);
void tl_lang_ptr__prim_store__2a6c3def(u8 *p0, const u8 *p1);
void tl_lang_ptr__prim_store__2ff68d49(u8 *p0, const u8 *p1);
void tl_lang_ptr__prim_store__58f0110f(u8 *p0, const u8 *p1);
void tl_lang_ptr__prim_store__80d5f98f(u8 *p0, const u8 *p1);
void tl_lang_ptr__prim_store__e1f0b7ef(u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__0ba83aa0(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__1d87eeaa(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__2b70f128(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__37530254(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__4d4498c8(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__da51d6cc(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__replace__dfa280af(u8 *__ret, u8 *p0, const u8 *p1);
void tl_lang_ptr__take__028bd506(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__0432f5de(u8 *__ret, u8 *p0);
u64 tl_lang_ptr__take__06ac6d8c(u8 *p0);
void tl_lang_ptr__take__1fff8d3e(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__2540b2e2(u8 *__ret, u8 *p0);
u8 tl_lang_ptr__take__32a1ea70(u8 *p0);
void tl_lang_ptr__take__36cdd564(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__54260e24(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__547e96e8(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__642a16ee(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__88a4508c(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__8b807f30(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__8d6328ea(u8 *__ret, u8 *p0);
u32 tl_lang_ptr__take__b0dee6f8(u8 *p0);
void tl_lang_ptr__take__b0e0a1ce(u8 *__ret, u8 *p0);
void tl_lang_ptr__take__c8cd3b5e(u8 *__ret, u8 *p0);
void tl_lang_ptr__with_mut__035aea0a(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__01220ead(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__05e30499(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__081b5411(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__0cda4113(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__0f061f9d(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__137258d3(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__18f65eb5(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__1d1f6195(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__224e0241(u8 *p0, u64 p1);
void tl_lang_ptr__write__2d1aa441(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__3671e7e7(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__367cfe75(u8 *p0, i32 p1);
void tl_lang_ptr__write__3698c83f(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__3d0b91cd(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__415da6a1(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__444dfd93(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__4870120b(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__5557ff8d(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__5f7f058b(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__64b35341(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__66627f95(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__6a823f2d(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__6d16689d(u8 *p0, u32 p1);
void tl_lang_ptr__write__7e5e781f(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__81a0c80b(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__88da9913(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__88f71421(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__8dd446b3(u8 *p0, u8 p1);
void tl_lang_ptr__write__aa162c25(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__b5f7959d(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__d2c733f7(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__ebfa45e7(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__f991934b(u8 *p0, const u8 *p1);
void tl_lang_ptr__write__fdd9e7b3(u8 *p0, const u8 *p1);

/* <*mut compiler::driver::a64_lower::PeepPromoSlot>::add<compiler::driver::a64_lower::PeepPromoSlot> */
u8 * tl_lang_ptr__add__00138e4c(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__001dc631(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::driver::c_lower::CDecl>::add<compiler::driver::c_lower::CDecl> */
u8 * tl_lang_ptr__add__001dc631(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 16UL);
}
/* <*mut compiler::front::parse::FieldPatAst>::add<compiler::front::parse::FieldPatAst> */
u8 * tl_lang_ptr__add__02685ef0(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__2befa8d3(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::add<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
u8 * tl_lang_ptr__add__028b1049(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 80UL);
}
/* <*const compiler::driver::a64_mono::MonoFieldLayout>::add<compiler::driver::a64_mono::MonoFieldLayout> */
u8 * tl_lang_ptr__add__041ee0b9(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 48UL);
}
/* <*mut compiler::driver::workspace::CratePlanNode>::add<compiler::driver::workspace::CratePlanNode> */
u8 * tl_lang_ptr__add__0462161a(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__89f3bc03(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const std::alloc::vec::Vec<usize>>::add<std::alloc::vec::Vec<usize>> */
u8 * tl_lang_ptr__add__05566e67(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 24UL);
}
/* <*mut lang::option::Option<u32>>::add<lang::option::Option<u32>> */
u8 * tl_lang_ptr__add__05e12f38(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__42076c21(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::GenericPathSeg>::add<compiler::front::parse::GenericPathSeg> */
u8 * tl_lang_ptr__add__06671c82(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__1b64b083(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::lex::FmtHoleSeg>::add<compiler::front::lex::FmtHoleSeg> */
u8 * tl_lang_ptr__add__06879b78(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__5b2dd781(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::Block>::add<compiler::front::parse::Block> */
u8 * tl_lang_ptr__add__08ccd13c(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__62b25703(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::StructInvAst>::add<compiler::front::parse::StructInvAst> */
u8 * tl_lang_ptr__add__0c74ea98(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__14bffc91(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const std::alloc::hashmap::Bucket<std::alloc::string::String, u8>>::add<std::alloc::hashmap::Bucket<std::alloc::string::String, u8>> */
u8 * tl_lang_ptr__add__0da9d539(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 40UL);
}
/* <*mut compiler::front::parse::TupleFieldAst>::add<compiler::front::parse::TupleFieldAst> */
u8 * tl_lang_ptr__add__0ea39022(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__ef4ed3f9(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::driver::a64_mono::MonoLayout>::add<compiler::driver::a64_mono::MonoLayout> */
u8 * tl_lang_ptr__add__115c4f88(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__1c24f27b(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, bool>>::add<std::alloc::hashmap::Bucket<std::alloc::string::String, bool>> */
u8 * tl_lang_ptr__add__12cff264(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__0da9d539(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut bool>::add<bool> */
u8 * tl_lang_ptr__add__13248446(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__16ab136b(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::PatElem>::add<compiler::front::parse::PatElem> */
u8 * tl_lang_ptr__add__14bffc91(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 32UL);
}
/* <*mut compiler::front::lex::CostLineAst>::add<compiler::front::lex::CostLineAst> */
u8 * tl_lang_ptr__add__15a54cac(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__5d8b958f(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const std::alloc::arena::Id<compiler::front::parse::Pat>>::add<std::alloc::arena::Id<compiler::front::parse::Pat>> */
u8 * tl_lang_ptr__add__162b438b(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 4UL);
}
/* <*const bool>::add<bool> */
u8 * tl_lang_ptr__add__16ab136b(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 1UL);
}
/* <*const compiler::driver::a64_mono::MonoFnInst>::add<compiler::driver::a64_mono::MonoFnInst> */
u8 * tl_lang_ptr__add__17927021(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 208UL);
}
/* <*const compiler::front::parse::GenericPathSeg>::add<compiler::front::parse::GenericPathSeg> */
u8 * tl_lang_ptr__add__1b64b083(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 64UL);
}
/* <*mut u32>::add<u32> */
u8 * tl_lang_ptr__add__1bb08a74(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__162b438b(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::Clause>::add<compiler::front::parse::Clause> */
u8 * tl_lang_ptr__add__1bb39326(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__88de02e3(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::driver::a64_mono::PendingUse>::add<compiler::driver::a64_mono::PendingUse> */
u8 * tl_lang_ptr__add__1c24f27b(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 72UL);
}
/* <*mut compiler::front::parse::MatchArm>::add<compiler::front::parse::MatchArm> */
u8 * tl_lang_ptr__add__1e1e1992(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__31f6ee8b(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::ClosureParamAst>::add<compiler::front::parse::ClosureParamAst> */
u8 * tl_lang_ptr__add__21192e89(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 88UL);
}
/* <*mut compiler::front::parse::Item>::add<compiler::front::parse::Item> */
u8 * tl_lang_ptr__add__24d7fad2(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__855ffce9(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::ClosureParamAst>::add<compiler::front::parse::ClosureParamAst> */
u8 * tl_lang_ptr__add__27bdc95a(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__21192e89(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::QuantBinder>::add<compiler::front::parse::QuantBinder> */
u8 * tl_lang_ptr__add__28871510(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__05566e67(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::driver::workspace::LoadedCrate>::add<compiler::driver::workspace::LoadedCrate> */
u8 * tl_lang_ptr__add__2890d292(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__e3aa4c5b(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::driver::workspace::FlatUseEntry>::add<compiler::driver::workspace::FlatUseEntry> */
u8 * tl_lang_ptr__add__28eb8098(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__7262eb4f(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::Expr>::add<compiler::front::parse::Expr> */
u8 * tl_lang_ptr__add__29a4efb7(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 176UL);
}
/* <*const compiler::front::parse::FieldPatAst>::add<compiler::front::parse::FieldPatAst> */
u8 * tl_lang_ptr__add__2befa8d3(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 112UL);
}
/* <*mut compiler::driver::a64_mono::MonoFile>::add<compiler::driver::a64_mono::MonoFile> */
u8 * tl_lang_ptr__add__2e79bd5c(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__433586a1(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::HandlerArm>::add<compiler::front::parse::HandlerArm> */
u8 * tl_lang_ptr__add__30fdcc64(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__d8516cf1(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::MatchArm>::add<compiler::front::parse::MatchArm> */
u8 * tl_lang_ptr__add__31f6ee8b(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 104UL);
}
/* <*const compiler::front::parse::TypeAst>::add<compiler::front::parse::TypeAst> */
u8 * tl_lang_ptr__add__368fa8d9(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 120UL);
}
/* <*const (u32, u32)>::add<(u32, u32)> */
u8 * tl_lang_ptr__add__42076c21(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 8UL);
}
/* <*const compiler::driver::a64_mono::MonoFile>::add<compiler::driver::a64_mono::MonoFile> */
u8 * tl_lang_ptr__add__433586a1(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 184UL);
}
/* <*mut compiler::front::parse::BoundAst>::add<compiler::front::parse::BoundAst> */
u8 * tl_lang_ptr__add__48c89354(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__5799c76f(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::passes::plugin_wire::FunFrameLayout>::add<compiler::passes::plugin_wire::FunFrameLayout> */
u8 * tl_lang_ptr__add__48ecb63e(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__028b1049(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::driver::workspace::DepSpec>::add<compiler::driver::workspace::DepSpec> */
u8 * tl_lang_ptr__add__4e61f97e(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__041ee0b9(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::CalcStep>::add<compiler::front::parse::CalcStep> */
u8 * tl_lang_ptr__add__5799c76f(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 168UL);
}
/* <*mut compiler::driver::workspace::LoadedFile>::add<compiler::driver::workspace::LoadedFile> */
u8 * tl_lang_ptr__add__5a8a5cc2(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__e3914fc9(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::ArgAst>::add<compiler::front::parse::ArgAst> */
u8 * tl_lang_ptr__add__5b2dd781(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 20UL);
}
/* <*mut compiler::driver::a64_mono::MonoExtraFile>::add<compiler::driver::a64_mono::MonoExtraFile> */
u8 * tl_lang_ptr__add__5bc55b32(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__dfa46a49(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::Pat>::add<compiler::front::parse::Pat> */
u8 * tl_lang_ptr__add__5bd72d60(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__5cac9763(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::Pat>::add<compiler::front::parse::Pat> */
u8 * tl_lang_ptr__add__5cac9763(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 256UL);
}
/* <*const compiler::front::lex::CostLineAst>::add<compiler::front::lex::CostLineAst> */
u8 * tl_lang_ptr__add__5d8b958f(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 96UL);
}
/* <*const compiler::front::parse::Block>::add<compiler::front::parse::Block> */
u8 * tl_lang_ptr__add__62b25703(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 28UL);
}
/* <*mut (u32, u32, u32)>::add<(u32, u32, u32)> */
u8 * tl_lang_ptr__add__6f1c913a(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__821b7aef(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::string::String>>::add<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::string::String>> */
u8 * tl_lang_ptr__add__7262eb4f(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 56UL);
}
/* <*const compiler::front::lex::FmtPiece>::add<compiler::front::lex::FmtPiece> */
u8 * tl_lang_ptr__add__77e8e953(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 224UL);
}
/* <*const compiler::front::parse::EffectMember>::add<compiler::front::parse::EffectMember> */
u8 * tl_lang_ptr__add__7a3d2407(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 496UL);
}
/* <*const std::alloc::hashmap::Bucket<u32, u32>>::add<std::alloc::hashmap::Bucket<u32, u32>> */
u8 * tl_lang_ptr__add__821b7aef(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 12UL);
}
/* <*mut compiler::front::parse::TypeAst>::add<compiler::front::parse::TypeAst> */
u8 * tl_lang_ptr__add__847a6752(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__368fa8d9(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::ImplMember>::add<compiler::front::parse::ImplMember> */
u8 * tl_lang_ptr__add__855ffce9(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 552UL);
}
/* <*const compiler::front::parse::Clause>::add<compiler::front::parse::Clause> */
u8 * tl_lang_ptr__add__88de02e3(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 160UL);
}
/* <*const compiler::driver::workspace::CratePlanNode>::add<compiler::driver::workspace::CratePlanNode> */
u8 * tl_lang_ptr__add__89f3bc03(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 640UL);
}
/* <*const compiler::driver::c_lower::CEmitFn>::add<compiler::driver::c_lower::CEmitFn> */
u8 * tl_lang_ptr__add__8a488e47(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 200UL);
}
/* <*mut compiler::driver::a64_mono::MonoFnInst>::add<compiler::driver::a64_mono::MonoFnInst> */
u8 * tl_lang_ptr__add__91987c0c(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__17927021(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::lex::FmtPiece>::add<compiler::front::lex::FmtPiece> */
u8 * tl_lang_ptr__add__9d65e9ba(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__77e8e953(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::Stmt>::add<compiler::front::parse::Stmt> */
u8 * tl_lang_ptr__add__a27121e4(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__29a4efb7(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::driver::c_lower::CEmitFn>::add<compiler::driver::c_lower::CEmitFn> */
u8 * tl_lang_ptr__add__b8844d5a(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__8a488e47(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut compiler::front::parse::VariantAst>::add<compiler::front::parse::VariantAst> */
u8 * tl_lang_ptr__add__b8e36956(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__ffd2caeb(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*mut machine::a64::emit::EmittedFun>::add<machine::a64::emit::EmittedFun> */
u8 * tl_lang_ptr__add__d5653472(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__fcdc44ab(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::HandlerArm>::add<compiler::front::parse::HandlerArm> */
u8 * tl_lang_ptr__add__d8516cf1(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 152UL);
}
/* <*const compiler::driver::a64_mono::MonoExtraFile>::add<compiler::driver::a64_mono::MonoExtraFile> */
u8 * tl_lang_ptr__add__dfa46a49(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 432UL);
}
/* <*const compiler::driver::workspace::LoadedFile>::add<compiler::driver::workspace::LoadedFile> */
u8 * tl_lang_ptr__add__e3914fc9(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 248UL);
}
/* <*const compiler::driver::workspace::LoadedCrate>::add<compiler::driver::workspace::LoadedCrate> */
u8 * tl_lang_ptr__add__e3aa4c5b(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 1016UL);
}
/* <*mut compiler::front::parse::EffectMember>::add<compiler::front::parse::EffectMember> */
u8 * tl_lang_ptr__add__e89ff5ce(u8 *p0, u64 p1){
 u8 *v2=0,*v3=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 v3=tl_lang_ptr__add__7a3d2407(v2,p1);
 return tl_lang_ptr__cast__0035124f(v3);
}
/* <*const compiler::front::parse::TupleFieldAst>::add<compiler::front::parse::TupleFieldAst> */
u8 * tl_lang_ptr__add__ef4ed3f9(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 144UL);
}
/* <*const machine::a64::emit::EmittedFun>::add<machine::a64::emit::EmittedFun> */
u8 * tl_lang_ptr__add__fcdc44ab(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 288UL);
}
/* <*const compiler::front::parse::VariantAst>::add<compiler::front::parse::VariantAst> */
u8 * tl_lang_ptr__add__ffd2caeb(u8 *p0, u64 p1){
 return tl_ptr_add(p0, p1 * 136UL);
}
/* <*mut compiler::front::parse::TupleFieldAst>::cast<compiler::front::parse::TupleFieldAst, u8> */
u8 * tl_lang_ptr__cast__0035124f(u8 *p0){
 return p0;
}
/* lang::ptr::dangling_mut<compiler::front::parse::ResultNameAst> */
u8 * tl_lang_ptr__dangling_mut__005758dc(void){
 return (u8 *)(tl_usize)4UL;
}
/* lang::ptr::dangling_mut<compiler::driver::a64_mono::MonoFnInst> */
u8 * tl_lang_ptr__dangling_mut__023abfb2(void){
 return (u8 *)(tl_usize)8UL;
}
/* lang::ptr::dangling_mut<()> */
u8 * tl_lang_ptr__dangling_mut__8078388a(void){
 return (u8 *)(tl_usize)1UL;
}
/* lang::ptr::prim_load<compiler::front::parse::Item> */
void tl_lang_ptr__prim_load__02bc3037(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 552u);
}
/* lang::ptr::prim_load<compiler::driver::a64_lower::FailFrameEntry> */
void tl_lang_ptr__prim_load__04bafa94(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 40u);
}
/* lang::ptr::prim_load<std::alloc::hashmap::Bucket<u64, usize>> */
void tl_lang_ptr__prim_load__078af87e(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 24u);
}
/* lang::ptr::prim_load<(usize, usize)> */
void tl_lang_ptr__prim_load__0d49eb88(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 16u);
}
/* lang::ptr::prim_load<compiler::driver::c_lower::CLoop> */
void tl_lang_ptr__prim_load__18e82992(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 80u);
}
/* lang::ptr::prim_load<compiler::driver::workspace::CratePlanNode> */
void tl_lang_ptr__prim_load__1c459a0b(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 640u);
}
/* lang::ptr::prim_load<compiler::driver::a64_lower::LoopEntry> */
void tl_lang_ptr__prim_load__223dfb2b(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 112u);
}
/* lang::ptr::prim_load<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>> */
void tl_lang_ptr__prim_load__2343a884(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 56u);
}
/* lang::ptr::prim_load<machine::a64::emit::EmittedFun> */
void tl_lang_ptr__prim_load__4cb80e23(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 288u);
}
/* lang::ptr::prim_load<compiler::driver::a64_lower::LocalEntry> */
void tl_lang_ptr__prim_load__74ad659a(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 48u);
}
/* lang::ptr::prim_load<compiler::driver::c_lower::CLocal> */
void tl_lang_ptr__prim_load__7c7f039d(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 72u);
}
/* lang::ptr::prim_load<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_lang_ptr__prim_load__80063337(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 12u);
}
/* lang::ptr::prim_store<std::alloc::hashmap::Bucket<std::alloc::string::String, u8>> */
void tl_lang_ptr__prim_store__045cc9c1(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 40u);
}
/* lang::ptr::prim_store<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_lang_ptr__prim_store__0c166fb0(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 12u);
}
/* lang::ptr::prim_store<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>> */
void tl_lang_ptr__prim_store__2a6c3def(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 56u);
}
/* lang::ptr::prim_store<(std::alloc::string::String, bool)> */
void tl_lang_ptr__prim_store__2ff68d49(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 32u);
}
/* lang::ptr::prim_store<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>> */
void tl_lang_ptr__prim_store__58f0110f(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 48u);
}
/* lang::ptr::prim_store<std::alloc::hashmap::Bucket<u64, usize>> */
void tl_lang_ptr__prim_store__80d5f98f(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 24u);
}
/* lang::ptr::prim_store<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
void tl_lang_ptr__prim_store__e1f0b7ef(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 80u);
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, u64>>::replace<std::alloc::hashmap::Bucket<std::alloc::string::String, u64>> */
void tl_lang_ptr__replace__0ba83aa0(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[5],v2[5],v4[5];
 tl_memcpy(v1,p1,40u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__04bafa94((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,40u);
 tl_lang_ptr__prim_store__045cc9c1(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,40u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>>::replace<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>> */
void tl_lang_ptr__replace__1d87eeaa(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[7],v2[7],v4[7];
 tl_memcpy(v1,p1,56u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__2343a884((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,56u);
 tl_lang_ptr__prim_store__2a6c3def(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,56u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<u64, usize>>::replace<std::alloc::hashmap::Bucket<u64, usize>> */
void tl_lang_ptr__replace__2b70f128(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[3],v2[3],v4[3];
 tl_memcpy(v1,p1,24u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__078af87e((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,24u);
 tl_lang_ptr__prim_store__80d5f98f(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,24u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::replace<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
void tl_lang_ptr__replace__37530254(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[10],v2[10],v4[10];
 tl_memcpy(v1,p1,80u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__18e82992((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,80u);
 tl_lang_ptr__prim_store__e1f0b7ef(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,80u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>>::replace<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>> */
void tl_lang_ptr__replace__4d4498c8(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[6],v2[6],v4[6];
 tl_memcpy(v1,p1,48u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__74ad659a((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,48u);
 tl_lang_ptr__prim_store__58f0110f(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,48u);
 return;
}
/* <*mut (std::alloc::string::String, bool)>::replace<(std::alloc::string::String, bool)> */
void tl_lang_ptr__replace__da51d6cc(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[4],v2[4],v4[4];
 tl_memcpy(v1,p1,32u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_array__copy__4f96dbbf((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,32u);
 tl_lang_ptr__prim_store__2ff68d49(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,32u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<u32, u32>>::replace<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_lang_ptr__replace__dfa280af(u8 *__ret, u8 *p0, const u8 *p1){
 u8 *v3=0;
 u64 v1[2],v2[2],v4[2];
 tl_memcpy(v1,p1,12u);
 v3=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__80063337((u8*)v4,v3);
 tl_memmove((u8*)v2,(u8*)v4,12u);
 tl_lang_ptr__prim_store__0c166fb0(p0,(u8*)v1);
 tl_memcpy(__ret,(u8*)v2,12u);
 return;
}
/* <*mut compiler::front::parse::Item>::take<compiler::front::parse::Item> */
void tl_lang_ptr__take__028bd506(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[69];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__02bc3037((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,552u);
 return;
}
/* <*mut compiler::driver::workspace::CratePlanNode>::take<compiler::driver::workspace::CratePlanNode> */
void tl_lang_ptr__take__0432f5de(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[80];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__1c459a0b((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,640u);
 return;
}
/* <*mut usize>::take<usize> */
u64 tl_lang_ptr__take__06ac6d8c(u8 *p0){
 u8 *v1=0;
 v1=tl_lang_ptr__cast__0035124f(p0);
 return tl_lang_int__copy__2010e18a(v1);
}
/* <*mut std::alloc::hashmap::Bucket<u64, u32>>::take<std::alloc::hashmap::Bucket<u64, u32>> */
void tl_lang_ptr__take__1fff8d3e(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[3];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__078af87e((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,24u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, u8>>::take<std::alloc::hashmap::Bucket<std::alloc::string::String, u8>> */
void tl_lang_ptr__take__2540b2e2(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[5];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__04bafa94((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,40u);
 return;
}
/* <*mut u8>::take<u8> */
u8 tl_lang_ptr__take__32a1ea70(u8 *p0){
 u8 *v1=0;
 v1=tl_lang_ptr__cast__0035124f(p0);
 return tl_lang_int__copy__af80c049(v1);
}
/* <*mut compiler::driver::c_lower::CLocal>::take<compiler::driver::c_lower::CLocal> */
void tl_lang_ptr__take__36cdd564(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[9];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__7c7f039d((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,72u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>::take<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>> */
void tl_lang_ptr__take__54260e24(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[7];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__2343a884((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,56u);
 return;
}
/* <*mut compiler::driver::c_lower::CLoop>::take<compiler::driver::c_lower::CLoop> */
void tl_lang_ptr__take__547e96e8(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[10];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__18e82992((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,80u);
 return;
}
/* <*mut compiler::driver::a64_lower::LocalEntry>::take<compiler::driver::a64_lower::LocalEntry> */
void tl_lang_ptr__take__642a16ee(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[6];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__74ad659a((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,48u);
 return;
}
/* <*mut (std::alloc::string::String, bool)>::take<(std::alloc::string::String, bool)> */
void tl_lang_ptr__take__88a4508c(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[4];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_array__copy__4f96dbbf((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,32u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<u32, u32>>::take<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_lang_ptr__take__8b807f30(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[2];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__80063337((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,12u);
 return;
}
/* <*mut (u32, u32, usize)>::take<(u32, u32, usize)> */
void tl_lang_ptr__take__8d6328ea(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[2];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__0d49eb88((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <*mut u32>::take<u32> */
u32 tl_lang_ptr__take__b0dee6f8(u8 *p0){
 u8 *v1=0;
 v1=tl_lang_ptr__cast__0035124f(p0);
 return tl_lang_int__copy__c1452c4e(v1);
}
/* <*mut machine::a64::emit::EmittedFun>::take<machine::a64::emit::EmittedFun> */
void tl_lang_ptr__take__b0e0a1ce(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[36];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__4cb80e23((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,288u);
 return;
}
/* <*mut compiler::driver::a64_lower::LoopEntry>::take<compiler::driver::a64_lower::LoopEntry> */
void tl_lang_ptr__take__c8cd3b5e(u8 *__ret, u8 *p0){
 u8 *v1=0;
 u64 v2[14];
 v1=tl_lang_ptr__cast__0035124f(p0);
 tl_lang_ptr__prim_load__223dfb2b((u8*)v2,v1);
 tl_memcpy(__ret,(u8*)v2,112u);
 return;
}
/* <*mut compiler::driver::a64_mono::MonoFile>::with_mut<(u64, u64), compiler::driver::a64_mono::MonoFile> */
void tl_lang_ptr__with_mut__035aea0a(u8 *p0, const u8 *p1){
 ((void (*)(u8 *, u8 *))tl_ld_fn(p1))(tl_ld_ptr(p1 + 8), p0);
}
/* <*mut compiler::driver::workspace::CrateExports>::write<compiler::driver::workspace::CrateExports> */
void tl_lang_ptr__write__01220ead(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 176u);
}
/* <*mut compiler::driver::c_lower::CLocal>::write<compiler::driver::c_lower::CLocal> */
void tl_lang_ptr__write__05e30499(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 72u);
}
/* <*mut compiler::front::lex::CostEntry>::write<compiler::front::lex::CostEntry> */
void tl_lang_ptr__write__081b5411(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 16u);
}
/* <*mut compiler::front::parse::CalcStep>::write<compiler::front::parse::CalcStep> */
void tl_lang_ptr__write__0cda4113(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 168u);
}
/* <*mut compiler::front::parse::UseTree>::write<compiler::front::parse::UseTree> */
void tl_lang_ptr__write__0f061f9d(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 88u);
}
/* <*mut compiler::front::parse::HandlerArm>::write<compiler::front::parse::HandlerArm> */
void tl_lang_ptr__write__137258d3(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 152u);
}
/* <*mut compiler::front::parse::FieldPatAst>::write<compiler::front::parse::FieldPatAst> */
void tl_lang_ptr__write__18f65eb5(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 112u);
}
/* <*mut (u32, bool)>::write<(u32, bool)> */
void tl_lang_ptr__write__1d1f6195(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 8u);
}
/* <*mut u64>::write<u64> */
void tl_lang_ptr__write__224e0241(u8 *p0, u64 p1){
 tl_st_u64(p0, p1);
}
/* <*mut compiler::front::parse::TraitMember>::write<compiler::front::parse::TraitMember> */
void tl_lang_ptr__write__2d1aa441(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 552u);
}
/* <*mut compiler::driver::a64_mono::MonoFile>::write<compiler::driver::a64_mono::MonoFile> */
void tl_lang_ptr__write__3671e7e7(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 184u);
}
/* <*mut i32>::write<i32> */
void tl_lang_ptr__write__367cfe75(u8 *p0, i32 p1){
 tl_st_i32(p0, p1);
}
/* <*mut compiler::driver::c_lower::CEmitFn>::write<compiler::driver::c_lower::CEmitFn> */
void tl_lang_ptr__write__3698c83f(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 200u);
}
/* <*mut std::alloc::arena::Id<compiler::front::parse::Expr>>::write<std::alloc::arena::Id<compiler::front::parse::Expr>> */
void tl_lang_ptr__write__3d0b91cd(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 4u);
}
/* <*mut compiler::front::parse::TypeAst>::write<compiler::front::parse::TypeAst> */
void tl_lang_ptr__write__415da6a1(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 120u);
}
/* <*mut compiler::driver::workspace::LoadedCrate>::write<compiler::driver::workspace::LoadedCrate> */
void tl_lang_ptr__write__444dfd93(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 1016u);
}
/* <*mut compiler::driver::a64_mono::MonoFnInst>::write<compiler::driver::a64_mono::MonoFnInst> */
void tl_lang_ptr__write__4870120b(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 208u);
}
/* <*mut compiler::front::lex::CostLineAst>::write<compiler::front::lex::CostLineAst> */
void tl_lang_ptr__write__5557ff8d(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 96u);
}
/* <*mut compiler::front::parse::GenericPathSeg>::write<compiler::front::parse::GenericPathSeg> */
void tl_lang_ptr__write__5f7f058b(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 64u);
}
/* <*mut compiler::obj::elf::ObjSymbol>::write<compiler::obj::elf::ObjSymbol> */
void tl_lang_ptr__write__64b35341(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 104u);
}
/* <*mut compiler::front::parse::Block>::write<compiler::front::parse::Block> */
void tl_lang_ptr__write__66627f95(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 28u);
}
/* <*mut compiler::front::parse::TupleFieldAst>::write<compiler::front::parse::TupleFieldAst> */
void tl_lang_ptr__write__6a823f2d(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 144u);
}
/* <*mut u32>::write<u32> */
void tl_lang_ptr__write__6d16689d(u8 *p0, u32 p1){
 tl_st_u32(p0, p1);
}
/* <*mut compiler::front::lex::FmtPiece>::write<compiler::front::lex::FmtPiece> */
void tl_lang_ptr__write__7e5e781f(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 224u);
}
/* <*mut compiler::front::parse::Clause>::write<compiler::front::parse::Clause> */
void tl_lang_ptr__write__81a0c80b(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 160u);
}
/* <*mut machine::a64::emit::EmittedFun>::write<machine::a64::emit::EmittedFun> */
void tl_lang_ptr__write__88da9913(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 288u);
}
/* <*mut compiler::front::parse::Pat>::write<compiler::front::parse::Pat> */
void tl_lang_ptr__write__88f71421(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 256u);
}
/* <*mut u8>::write<u8> */
void tl_lang_ptr__write__8dd446b3(u8 *p0, u8 p1){
 tl_st_u8(p0, p1);
}
/* <*mut compiler::driver::a64_mono::MonoExtraFile>::write<compiler::driver::a64_mono::MonoExtraFile> */
void tl_lang_ptr__write__aa162c25(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 432u);
}
/* <*mut compiler::driver::workspace::LoadedFile>::write<compiler::driver::workspace::LoadedFile> */
void tl_lang_ptr__write__b5f7959d(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 248u);
}
/* <*mut compiler::front::parse::ArgAst>::write<compiler::front::parse::ArgAst> */
void tl_lang_ptr__write__d2c733f7(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 20u);
}
/* <*mut compiler::front::parse::VariantAst>::write<compiler::front::parse::VariantAst> */
void tl_lang_ptr__write__ebfa45e7(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 136u);
}
/* <*mut compiler::front::parse::EffectMember>::write<compiler::front::parse::EffectMember> */
void tl_lang_ptr__write__f991934b(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 496u);
}
/* <*mut compiler::driver::workspace::CratePlanNode>::write<compiler::driver::workspace::CratePlanNode> */
void tl_lang_ptr__write__fdd9e7b3(u8 *p0, const u8 *p1){
 tl_memmove(p0, p1, 640u);
}
