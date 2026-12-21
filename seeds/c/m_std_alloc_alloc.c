/* module: std::alloc::alloc */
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
extern u8 *tl_a64_alloc_bytes(tl_usize, tl_usize);
extern void tl_a64_dealloc_bytes(u8 *, tl_usize, tl_usize);
extern void tl_a64_trap(u64);
static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}
static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static u64 tl_sub_u64(u64 a,u64 b){if(a<b){tl_a64_trap(5UL);}return a-b;}
static u64 tl_mul_u64(u64 a,u64 b){if(((a|b)>>32)!=0UL&&a!=0UL&&b>18446744073709551615UL/a){tl_a64_trap(5UL);}return a*b;}
static u64 tl_div_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a/b;}
extern u64 tl_lang_int__cast_unsigned__6c098a96(i64 p0);
extern u8 * tl_lang_ptr__cast__0035124f(u8 *p0);
extern u8 * tl_lang_ptr__dangling_mut__005758dc(void);
extern u8 * tl_lang_ptr__dangling_mut__023abfb2(void);
extern u8 * tl_lang_ptr__dangling_mut__8078388a(void);
extern void tl_lang_trap__unreachable(void);
extern u64 tl_std_mem__align_of__03908c0b(void);
extern u64 tl_std_mem__align_of__06c5de0f(void);
extern u64 tl_std_mem__align_of__8b3f6b00(void);
extern u64 tl_std_mem__size_of__09b9068f(void);
extern u64 tl_std_mem__size_of__0f643542(void);
extern u64 tl_std_mem__size_of__173a5193(void);
extern u64 tl_std_mem__size_of__19724b06(void);
extern u64 tl_std_mem__size_of__1973dd75(void);
extern u64 tl_std_mem__size_of__19ab57fe(void);
extern u64 tl_std_mem__size_of__1b5f49d5(void);
extern u64 tl_std_mem__size_of__1bbc1746(void);
extern u64 tl_std_mem__size_of__28e67c7d(void);
extern u64 tl_std_mem__size_of__29b50ddc(void);
extern u64 tl_std_mem__size_of__35f7c01b(void);
extern u64 tl_std_mem__size_of__3cf58a4a(void);
extern u64 tl_std_mem__size_of__45a5835f(void);
extern u64 tl_std_mem__size_of__463fd2f5(void);
extern u64 tl_std_mem__size_of__51871cef(void);
extern u64 tl_std_mem__size_of__64c047cf(void);
extern u64 tl_std_mem__size_of__6500d9a2(void);
extern u64 tl_std_mem__size_of__6cfe6397(void);
extern u64 tl_std_mem__size_of__6dabaafc(void);
extern u64 tl_std_mem__size_of__6e260d37(void);
extern u64 tl_std_mem__size_of__73a73430(void);
extern u64 tl_std_mem__size_of__73e0a166(void);
extern u64 tl_std_mem__size_of__76562c13(void);
extern u64 tl_std_mem__size_of__7aa47cb6(void);
extern u64 tl_std_mem__size_of__7e23e3a5(void);
extern u64 tl_std_mem__size_of__87007907(void);
extern u64 tl_std_mem__size_of__8cabc272(void);
extern u64 tl_std_mem__size_of__9f40b476(void);
extern u64 tl_std_mem__size_of__a44b70ff(void);
extern u64 tl_std_mem__size_of__bac535b6(void);
extern u64 tl_std_mem__size_of__c8350723(void);
extern u64 tl_std_mem__size_of__ca8049c6(void);
extern u64 tl_std_mem__size_of__d19ec326(void);
extern u64 tl_std_mem__size_of__dc101bb8(void);
extern u64 tl_std_mem__size_of__fa067e8d(void);
u8 * tl_std_alloc_alloc__alloc_array__003a28a2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__005bd25a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__00ae27aa(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__02629660(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__066625ce(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__06c3778a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__096fa1b2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__098fbc66(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__0a8b8f06(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__0be6d8c0(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__0d4733a6(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__11ed0896(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__1440f8d4(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__15580882(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__16f6305c(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__17233694(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__191abdc2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__1a5c022a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__1fa0ccb2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__2b45cef2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__2b78bf2a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__32b65474(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__3929729a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__3ac252b2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__40c31a3a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__501c12d6(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__58618792(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__659393c4(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__65c6ab0a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__6ba8f05a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__7250693e(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__7a7ce9fa(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__7efc82a2(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__81993094(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__8272db3a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__8afc908e(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__8ee3043a(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__b409b17e(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__bb090c82(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__e957dd86(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__eb82dcba(u64 p0);
u8 * tl_std_alloc_alloc__alloc_array__fd3dbc5a(u64 p0);
void tl_std_alloc_alloc__alloc_overflow(void);
u8 tl_std_alloc_alloc__array_size_fits(u64 p0, u64 p1);
void tl_std_alloc_alloc__check_array_size(u64 p0, u64 p1);
u64 tl_std_alloc_alloc__checked_cap_add(u64 p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__019def26(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__0381e0bc(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__05730b92(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__06601bec(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__06c03904(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__0bf8563c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__0d90b790(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__14c78f50(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__16d1cf7c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__17682286(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__18435c74(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__197e0ce4(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__19dbe91a(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__1ef5658a(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__244ec692(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__26fc2e14(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__29efefb0(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__2df4a980(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__2ff8b3e6(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__3210348c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__34fe32d8(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__35caee0c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__370b03cc(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__3d827488(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__4432a99e(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__4b22a012(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__4ceada78(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__4e99e04c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__52500cac(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__553c79c6(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__64c75cb4(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__693f0518(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__6a351f0c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__706ce174(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__7fac4738(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__87215036(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__9a38ba5a(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__a86ce7cc(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__b2cdd686(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__bbd093d4(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__d2de251c(u8 *p0, u64 p1);
void tl_std_alloc_alloc__dealloc_array__d3ec4b0c(u8 *p0, u64 p1);

/* std::alloc::alloc::alloc_array<compiler::driver::a64_mono::MonoVariantLayout> */
u8 * tl_std_alloc_alloc__alloc_array__003a28a2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__6e260d37();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__6e260d37();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::c_lower::CLoop> */
u8 * tl_std_alloc_alloc__alloc_array__005bd25a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__6500d9a2();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__6500d9a2();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::ArgAst> */
u8 * tl_std_alloc_alloc__alloc_array__00ae27aa(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__45a5835f();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__45a5835f();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::TraitMember> */
u8 * tl_std_alloc_alloc__alloc_array__02629660(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__0f643542();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__0f643542();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::lex::FmtPiece> */
u8 * tl_std_alloc_alloc__alloc_array__066625ce(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__6dabaafc();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__6dabaafc();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::WherePredAst> */
u8 * tl_std_alloc_alloc__alloc_array__06c3778a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__7e23e3a5();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__7e23e3a5();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::lex::FStringLit> */
u8 * tl_std_alloc_alloc__alloc_array__096fa1b2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__463fd2f5();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__463fd2f5();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::lex::CostLineAst> */
u8 * tl_std_alloc_alloc__alloc_array__098fbc66(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__73a73430();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__73a73430();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<machine::a64::emit::RelocRequest> */
u8 * tl_std_alloc_alloc__alloc_array__0a8b8f06(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__09b9068f();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__09b9068f();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::TypeAst> */
u8 * tl_std_alloc_alloc__alloc_array__0be6d8c0(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__1973dd75();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__1973dd75();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::IndArm> */
u8 * tl_std_alloc_alloc__alloc_array__0d4733a6(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__173a5193();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__173a5193();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<std::alloc::arena::Id<compiler::front::parse::Pat>> */
u8 * tl_std_alloc_alloc__alloc_array__11ed0896(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__align_of__06c5de0f();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__align_of__06c5de0f();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::TupleFieldAst> */
u8 * tl_std_alloc_alloc__alloc_array__1440f8d4(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__a44b70ff();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__a44b70ff();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::AttrArgAst> */
u8 * tl_std_alloc_alloc__alloc_array__15580882(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__09b9068f();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__09b9068f();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<(u32, u32, usize)> */
u8 * tl_std_alloc_alloc__alloc_array__16f6305c(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__35f7c01b();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__35f7c01b();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<u64> */
u8 * tl_std_alloc_alloc__alloc_array__17233694(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__align_of__03908c0b();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__align_of__03908c0b();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::workspace::CratePlanNode> */
u8 * tl_std_alloc_alloc__alloc_array__191abdc2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__9f40b476();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__9f40b476();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<bool> */
u8 * tl_std_alloc_alloc__alloc_array__1a5c022a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__8078388a();
 goto L1;
L0:;
 v6=tl_std_mem__align_of__8b3f6b00();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__8078388a();
 goto L3;
L2:;
 v12=tl_std_mem__align_of__8b3f6b00();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__8b3f6b00();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::workspace::DepSpec> */
u8 * tl_std_alloc_alloc__alloc_array__1fa0ccb2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__51871cef();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__51871cef();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<(usize, compiler::driver::c_lower::CVal)> */
u8 * tl_std_alloc_alloc__alloc_array__2b45cef2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__29b50ddc();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__29b50ddc();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::QuantBinder> */
u8 * tl_std_alloc_alloc__alloc_array__2b78bf2a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__29b50ddc();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__29b50ddc();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::JArgAst> */
u8 * tl_std_alloc_alloc__alloc_array__32b65474(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__35f7c01b();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__35f7c01b();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::a64_mono::MonoFnInst> */
u8 * tl_std_alloc_alloc__alloc_array__3929729a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__fa067e8d();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__fa067e8d();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<std::alloc::hashmap::Bucket<u32, u32>> */
u8 * tl_std_alloc_alloc__alloc_array__3ac252b2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__1b5f49d5();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__1b5f49d5();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::FieldPatAst> */
u8 * tl_std_alloc_alloc__alloc_array__40c31a3a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__1bbc1746();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__1bbc1746();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::MatchArm> */
u8 * tl_std_alloc_alloc__alloc_array__501c12d6(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__19724b06();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__19724b06();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::HandlerArm> */
u8 * tl_std_alloc_alloc__alloc_array__58618792(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__28e67c7d();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__28e67c7d();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::workspace::LoadedFile> */
u8 * tl_std_alloc_alloc__alloc_array__659393c4(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__c8350723();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__c8350723();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::UseTree> */
u8 * tl_std_alloc_alloc__alloc_array__65c6ab0a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__64c047cf();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__64c047cf();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::LoanSourceAst> */
u8 * tl_std_alloc_alloc__alloc_array__6ba8f05a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__7aa47cb6();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__7aa47cb6();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::a64_mono::MonoFile> */
u8 * tl_std_alloc_alloc__alloc_array__7250693e(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__87007907();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__87007907();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::workspace::LoadedCrate> */
u8 * tl_std_alloc_alloc__alloc_array__7a7ce9fa(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__d19ec326();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__d19ec326();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::workspace::CrateExports> */
u8 * tl_std_alloc_alloc__alloc_array__7efc82a2(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__3cf58a4a();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__3cf58a4a();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::a64_mono::MonoExtraFile> */
u8 * tl_std_alloc_alloc__alloc_array__81993094(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__76562c13();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__76562c13();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::driver::c_lower::CEmitFn> */
u8 * tl_std_alloc_alloc__alloc_array__8272db3a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__73e0a166();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__73e0a166();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::Clause> */
u8 * tl_std_alloc_alloc__alloc_array__8afc908e(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__dc101bb8();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__dc101bb8();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::Pat> */
u8 * tl_std_alloc_alloc__alloc_array__8ee3043a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__ca8049c6();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__ca8049c6();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<(u32, u32)> */
u8 * tl_std_alloc_alloc__alloc_array__b409b17e(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L1;
L0:;
 v6=tl_std_mem__align_of__03908c0b();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__005758dc();
 goto L3;
L2:;
 v12=tl_std_mem__align_of__03908c0b();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__06c5de0f();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::EffectMember> */
u8 * tl_std_alloc_alloc__alloc_array__bb090c82(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__8cabc272();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__8cabc272();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::BoundAst> */
u8 * tl_std_alloc_alloc__alloc_array__e957dd86(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__6cfe6397();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__6cfe6397();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<compiler::front::parse::VariantAst> */
u8 * tl_std_alloc_alloc__alloc_array__eb82dcba(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__19ab57fe();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__19ab57fe();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_array<machine::a64::emit::EmittedFun> */
u8 * tl_std_alloc_alloc__alloc_array__fd3dbc5a(u64 p0){
 u64 v6=0,v12=0,v14=0,v16=0;
 u8 *v1=0,*v18=0;
 if((((u8)((p0)==(0UL)?1u:0u)))==0u) goto L0;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L1;
L0:;
 v6=tl_std_mem__size_of__bac535b6();
 if((((u8)((v6)==(0UL)?1u:0u)))==0u) goto L2;
 v1=tl_lang_ptr__dangling_mut__023abfb2();
 goto L3;
L2:;
 v12=tl_std_mem__size_of__bac535b6();
 v14=tl_mul_u64(p0,v12);
 v16=tl_std_mem__align_of__03908c0b();
 v18=tl_a64_alloc_bytes((tl_usize)(v14),(tl_usize)(v16));
 v1=tl_lang_ptr__cast__0035124f(v18);
L3:;
L1:;
 return v1;
}
/* std::alloc::alloc::alloc_overflow */
void tl_std_alloc_alloc__alloc_overflow(void){
 (void)(tl_a64_alloc_bytes((tl_usize)(18446744073709551615UL),(tl_usize)(1UL)));
 tl_lang_trap__unreachable();
}
/* std::alloc::alloc::array_size_fits */
u8 tl_std_alloc_alloc__array_size_fits(u64 p0, u64 p1){
 u8 v2=0;
 u64 v7=0,v8=0;
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L0;
 v7=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 v8=tl_div_u64(v7,p1);
 v2=((u8)((p0)<=(v8)?1u:0u));
 goto L1;
L0:;
 v2=(u8)1u;
L1:;
 return v2;
}
/* std::alloc::alloc::check_array_size */
void tl_std_alloc_alloc__check_array_size(u64 p0, u64 p1){
 u8 v2=0;
 v2=tl_std_alloc_alloc__array_size_fits(p0,p1);
 if((((u8)((v2)==0u?1u:0u)))==0u) goto L0;
 tl_std_alloc_alloc__alloc_overflow();
 goto L1;
L0:;
L1:;
 return;
}
/* std::alloc::alloc::checked_cap_add */
u64 tl_std_alloc_alloc__checked_cap_add(u64 p0, u64 p1){
 u64 v3=0;
 v3=tl_sub_u64(18446744073709551615UL,p0);
 if((((u8)((p1)>(v3)?1u:0u)))==0u) goto L0;
 tl_std_alloc_alloc__alloc_overflow();
 goto L1;
L0:;
L1:;
 return tl_add_u64(p0,p1);
}
/* std::alloc::alloc::dealloc_array<(u32, bool)> */
void tl_std_alloc_alloc__dealloc_array__019def26(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__align_of__03908c0b();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<(std::alloc::string::String, u32, u8, u32)> */
void tl_std_alloc_alloc__dealloc_array__0381e0bc(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__463fd2f5();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<std::alloc::hashmap::Bucket<u64, usize>> */
void tl_std_alloc_alloc__dealloc_array__05730b92(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__29b50ddc();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<(std::alloc::string::String, bool)> */
void tl_std_alloc_alloc__dealloc_array__06601bec(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__09b9068f();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::workspace::CratePlanNode> */
void tl_std_alloc_alloc__dealloc_array__06c03904(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__9f40b476();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::Pat> */
void tl_std_alloc_alloc__dealloc_array__0bf8563c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__ca8049c6();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_mono::MonoFnInst> */
void tl_std_alloc_alloc__dealloc_array__0d90b790(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__fa067e8d();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::resolve::CrateId> */
void tl_std_alloc_alloc__dealloc_array__14c78f50(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__align_of__06c5de0f();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::GenericArgAst> */
void tl_std_alloc_alloc__dealloc_array__16d1cf7c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__6500d9a2();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::TypeAst> */
void tl_std_alloc_alloc__dealloc_array__17682286(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__1973dd75();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::FieldDeclAst> */
void tl_std_alloc_alloc__dealloc_array__18435c74(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__3cf58a4a();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<bool> */
void tl_std_alloc_alloc__dealloc_array__197e0ce4(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__align_of__8b3f6b00();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__8b3f6b00();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_mono::MonoFieldLayout> */
void tl_std_alloc_alloc__dealloc_array__19dbe91a(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__51871cef();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::ResultNameAst> */
void tl_std_alloc_alloc__dealloc_array__1ef5658a(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__09b9068f();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<(usize, bool)> */
void tl_std_alloc_alloc__dealloc_array__244ec692(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__35f7c01b();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::VariantAst> */
void tl_std_alloc_alloc__dealloc_array__26fc2e14(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__19ab57fe();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::FieldInitAst> */
void tl_std_alloc_alloc__dealloc_array__29efefb0(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__1bbc1746();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_lower::AbiParamLoc> */
void tl_std_alloc_alloc__dealloc_array__2df4a980(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__29b50ddc();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::CallJStep> */
void tl_std_alloc_alloc__dealloc_array__2ff8b3e6(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__173a5193();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::MatchArm> */
void tl_std_alloc_alloc__dealloc_array__3210348c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__19724b06();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::EffectMember> */
void tl_std_alloc_alloc__dealloc_array__34fe32d8(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__8cabc272();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::Item> */
void tl_std_alloc_alloc__dealloc_array__35caee0c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__0f643542();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::BoundAst> */
void tl_std_alloc_alloc__dealloc_array__370b03cc(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__6cfe6397();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>> */
void tl_std_alloc_alloc__dealloc_array__3d827488(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__7e23e3a5();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::ClosureParamAst> */
void tl_std_alloc_alloc__dealloc_array__4432a99e(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__64c047cf();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<u64> */
void tl_std_alloc_alloc__dealloc_array__4b22a012(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__align_of__03908c0b();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::passes::plugin_wire::CallSiteFrameInfo> */
void tl_std_alloc_alloc__dealloc_array__4ceada78(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__6e260d37();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::lex::CostLineAst> */
void tl_std_alloc_alloc__dealloc_array__4e99e04c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__73a73430();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::Clause> */
void tl_std_alloc_alloc__dealloc_array__52500cac(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__dc101bb8();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::workspace::LoadedFile> */
void tl_std_alloc_alloc__dealloc_array__553c79c6(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__c8350723();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::lex::FmtPiece> */
void tl_std_alloc_alloc__dealloc_array__64c75cb4(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__6dabaafc();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::HandlerArm> */
void tl_std_alloc_alloc__dealloc_array__693f0518(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__28e67c7d();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<machine::a64::emit::EmittedFun> */
void tl_std_alloc_alloc__dealloc_array__6a351f0c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__bac535b6();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_lower::PeepPromoSlot> */
void tl_std_alloc_alloc__dealloc_array__706ce174(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__35f7c01b();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::c_lower::CEmitFn> */
void tl_std_alloc_alloc__dealloc_array__7fac4738(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__73e0a166();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_mono::MonoExtraFile> */
void tl_std_alloc_alloc__dealloc_array__87215036(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__76562c13();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_lower::LoweredVal> */
void tl_std_alloc_alloc__dealloc_array__9a38ba5a(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__1b5f49d5();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::workspace::LoadedCrate> */
void tl_std_alloc_alloc__dealloc_array__a86ce7cc(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__d19ec326();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::TupleFieldAst> */
void tl_std_alloc_alloc__dealloc_array__b2cdd686(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__a44b70ff();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::LoanSourceAst> */
void tl_std_alloc_alloc__dealloc_array__bbd093d4(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__7aa47cb6();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::driver::a64_mono::MonoFile> */
void tl_std_alloc_alloc__dealloc_array__d2de251c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__87007907();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__03908c0b();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
/* std::alloc::alloc::dealloc_array<compiler::front::parse::ArgAst> */
void tl_std_alloc_alloc__dealloc_array__d3ec4b0c(u8 *p0, u64 p1){
 u8 v4=0;
 u64 v3=0,v10=0,v12=0;
 u8 *v11=0;
 v3=tl_std_mem__size_of__45a5835f();
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v4=((u8)((v3)==(0UL)?1u:0u));
 goto L3;
L2:;
 v4=(u8)1u;
L3:;
 if((v4)==0u) goto L0;
 goto L1;
L0:;
 v10=tl_mul_u64(p1,v3);
 v11=tl_lang_ptr__cast__0035124f(p0);
 v12=tl_std_mem__align_of__06c5de0f();
 tl_a64_dealloc_bytes(v11,(tl_usize)(v10),(tl_usize)(v12));
L1:;
 return;
}
