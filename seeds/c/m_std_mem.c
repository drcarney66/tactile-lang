/* module: std::mem */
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
extern void tl_lang_drop__drop__52e68d43(const u8 *p0);
extern void tl_lang_drop__drop__537d74c1(u64 p0);
extern void tl_lang_drop__drop__82746151(const u8 *p0);
extern void tl_lang_drop__drop__a63edbf1(u32 p0);
extern void tl_lang_drop__drop__bf3880b7(u8 p0);
u64 tl_std_mem__align_of__03908c0b(void);
u64 tl_std_mem__align_of__06c5de0f(void);
u64 tl_std_mem__align_of__8b3f6b00(void);
void tl_std_mem__drop__0778df31(u8 p0);
void tl_std_mem__drop__142a497b(const u8 *p0);
void tl_std_mem__drop__1b2d0d0d(const u8 *p0);
void tl_std_mem__drop__4802c8b3(u64 p0);
void tl_std_mem__drop__b3aaf193(u32 p0);
void tl_std_mem__replace__04626e2d(u8 *__ret, u8 *p0, const u8 *p1);
u64 tl_std_mem__size_of__09b9068f(void);
u64 tl_std_mem__size_of__0f643542(void);
u64 tl_std_mem__size_of__173a5193(void);
u64 tl_std_mem__size_of__19724b06(void);
u64 tl_std_mem__size_of__1973dd75(void);
u64 tl_std_mem__size_of__19ab57fe(void);
u64 tl_std_mem__size_of__1b5f49d5(void);
u64 tl_std_mem__size_of__1bbc1746(void);
u64 tl_std_mem__size_of__28e67c7d(void);
u64 tl_std_mem__size_of__29b50ddc(void);
u64 tl_std_mem__size_of__35f7c01b(void);
u64 tl_std_mem__size_of__3cf58a4a(void);
u64 tl_std_mem__size_of__45a5835f(void);
u64 tl_std_mem__size_of__463fd2f5(void);
u64 tl_std_mem__size_of__51871cef(void);
u64 tl_std_mem__size_of__64c047cf(void);
u64 tl_std_mem__size_of__6500d9a2(void);
u64 tl_std_mem__size_of__6cfe6397(void);
u64 tl_std_mem__size_of__6dabaafc(void);
u64 tl_std_mem__size_of__6e260d37(void);
u64 tl_std_mem__size_of__73a73430(void);
u64 tl_std_mem__size_of__73e0a166(void);
u64 tl_std_mem__size_of__76562c13(void);
u64 tl_std_mem__size_of__7aa47cb6(void);
u64 tl_std_mem__size_of__7e23e3a5(void);
u64 tl_std_mem__size_of__87007907(void);
u64 tl_std_mem__size_of__8cabc272(void);
u64 tl_std_mem__size_of__9f40b476(void);
u64 tl_std_mem__size_of__a44b70ff(void);
u64 tl_std_mem__size_of__bac535b6(void);
u64 tl_std_mem__size_of__c8350723(void);
u64 tl_std_mem__size_of__ca8049c6(void);
u64 tl_std_mem__size_of__d19ec326(void);
u64 tl_std_mem__size_of__dc101bb8(void);
u64 tl_std_mem__size_of__fa067e8d(void);

/* std::mem::align_of<(usize, bool)> */
u64 tl_std_mem__align_of__03908c0b(void){
 return 8UL;
}
/* std::mem::align_of<(u32, u32, u32)> */
u64 tl_std_mem__align_of__06c5de0f(void){
 return 4UL;
}
/* std::mem::align_of<bool> */
u64 tl_std_mem__align_of__8b3f6b00(void){
 return 1UL;
}
/* std::mem::drop<u8> */
void tl_std_mem__drop__0778df31(u8 p0){
 tl_lang_drop__drop__bf3880b7(p0);
 return;
}
/* std::mem::drop<std::alloc::string::String> */
void tl_std_mem__drop__142a497b(const u8 *p0){
 u64 v0[3];
 tl_memcpy(v0,p0,24u);
 tl_lang_drop__drop__82746151((u8*)v0);
 return;
}
/* std::mem::drop<(u64, u64)> */
void tl_std_mem__drop__1b2d0d0d(const u8 *p0){
 u64 v0[2];
 tl_memcpy(v0,p0,16u);
 tl_lang_drop__drop__52e68d43((u8*)v0);
 return;
}
/* std::mem::drop<usize> */
void tl_std_mem__drop__4802c8b3(u64 p0){
 tl_lang_drop__drop__537d74c1(p0);
 return;
}
/* std::mem::drop<u32> */
void tl_std_mem__drop__b3aaf193(u32 p0){
 tl_lang_drop__drop__a63edbf1(p0);
 return;
}
/* std::mem::replace<std::alloc::vec::Vec<machine::a64::emit::EmittedFun>> */
void tl_std_mem__replace__04626e2d(u8 *__ret, u8 *p0, const u8 *p1){
 u64 _tmp[3];
 tl_memcpy(_tmp, p0, 24u);
 tl_memmove(p0, p1, 24u);
 tl_memcpy(__ret, _tmp, 24u);
}
/* std::mem::size_of<machine::a64::emit::RelocRequest> */
u64 tl_std_mem__size_of__09b9068f(void){
 return 32UL;
}
/* std::mem::size_of<compiler::front::parse::Item> */
u64 tl_std_mem__size_of__0f643542(void){
 return 552UL;
}
/* std::mem::size_of<compiler::obj::elf::ObjSection> */
u64 tl_std_mem__size_of__173a5193(void){
 return 72UL;
}
/* std::mem::size_of<compiler::obj::elf::ObjSymbol> */
u64 tl_std_mem__size_of__19724b06(void){
 return 104UL;
}
/* std::mem::size_of<compiler::front::parse::TypeAst> */
u64 tl_std_mem__size_of__1973dd75(void){
 return 120UL;
}
/* std::mem::size_of<compiler::front::parse::VariantAst> */
u64 tl_std_mem__size_of__19ab57fe(void){
 return 136UL;
}
/* std::mem::size_of<(u32, u32, u32)> */
u64 tl_std_mem__size_of__1b5f49d5(void){
 return 12UL;
}
/* std::mem::size_of<compiler::driver::a64_lower::LoopEntry> */
u64 tl_std_mem__size_of__1bbc1746(void){
 return 112UL;
}
/* std::mem::size_of<compiler::front::parse::HandlerArm> */
u64 tl_std_mem__size_of__28e67c7d(void){
 return 152UL;
}
/* std::mem::size_of<std::alloc::string::String> */
u64 tl_std_mem__size_of__29b50ddc(void){
 return 24UL;
}
/* std::mem::size_of<compiler::driver::a64_lower::PeepSlive> */
u64 tl_std_mem__size_of__35f7c01b(void){
 return 16UL;
}
/* std::mem::size_of<compiler::front::parse::Expr> */
u64 tl_std_mem__size_of__3cf58a4a(void){
 return 176UL;
}
/* std::mem::size_of<compiler::front::lex::FmtHoleSeg> */
u64 tl_std_mem__size_of__45a5835f(void){
 return 20UL;
}
/* std::mem::size_of<compiler::driver::a64_lower::FailFrameEntry> */
u64 tl_std_mem__size_of__463fd2f5(void){
 return 40UL;
}
/* std::mem::size_of<compiler::driver::c_lower::CRodataItem> */
u64 tl_std_mem__size_of__51871cef(void){
 return 48UL;
}
/* std::mem::size_of<compiler::front::parse::ClosureParamAst> */
u64 tl_std_mem__size_of__64c047cf(void){
 return 88UL;
}
/* std::mem::size_of<compiler::front::parse::GenericArgAst> */
u64 tl_std_mem__size_of__6500d9a2(void){
 return 80UL;
}
/* std::mem::size_of<compiler::front::parse::BoundAst> */
u64 tl_std_mem__size_of__6cfe6397(void){
 return 168UL;
}
/* std::mem::size_of<compiler::front::lex::FmtPiece> */
u64 tl_std_mem__size_of__6dabaafc(void){
 return 224UL;
}
/* std::mem::size_of<compiler::passes::plugin_wire::CallSiteFrameInfo> */
u64 tl_std_mem__size_of__6e260d37(void){
 return 64UL;
}
/* std::mem::size_of<compiler::front::lex::CostLineAst> */
u64 tl_std_mem__size_of__73a73430(void){
 return 96UL;
}
/* std::mem::size_of<compiler::driver::c_lower::CEmitFn> */
u64 tl_std_mem__size_of__73e0a166(void){
 return 200UL;
}
/* std::mem::size_of<compiler::driver::a64_mono::MonoExtraFile> */
u64 tl_std_mem__size_of__76562c13(void){
 return 432UL;
}
/* std::mem::size_of<compiler::front::parse::Block> */
u64 tl_std_mem__size_of__7aa47cb6(void){
 return 28UL;
}
/* std::mem::size_of<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>> */
u64 tl_std_mem__size_of__7e23e3a5(void){
 return 56UL;
}
/* std::mem::size_of<compiler::driver::a64_mono::MonoFile> */
u64 tl_std_mem__size_of__87007907(void){
 return 184UL;
}
/* std::mem::size_of<compiler::front::parse::EffectMember> */
u64 tl_std_mem__size_of__8cabc272(void){
 return 496UL;
}
/* std::mem::size_of<compiler::driver::workspace::CratePlanNode> */
u64 tl_std_mem__size_of__9f40b476(void){
 return 640UL;
}
/* std::mem::size_of<compiler::front::parse::TupleFieldAst> */
u64 tl_std_mem__size_of__a44b70ff(void){
 return 144UL;
}
/* std::mem::size_of<machine::a64::emit::EmittedFun> */
u64 tl_std_mem__size_of__bac535b6(void){
 return 288UL;
}
/* std::mem::size_of<compiler::driver::workspace::LoadedFile> */
u64 tl_std_mem__size_of__c8350723(void){
 return 248UL;
}
/* std::mem::size_of<compiler::front::parse::Pat> */
u64 tl_std_mem__size_of__ca8049c6(void){
 return 256UL;
}
/* std::mem::size_of<compiler::driver::workspace::LoadedCrate> */
u64 tl_std_mem__size_of__d19ec326(void){
 return 1016UL;
}
/* std::mem::size_of<compiler::front::parse::Clause> */
u64 tl_std_mem__size_of__dc101bb8(void){
 return 160UL;
}
/* std::mem::size_of<compiler::driver::a64_mono::MonoFnInst> */
u64 tl_std_mem__size_of__fa067e8d(void){
 return 208UL;
}
