/* module: std::alloc::vec */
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
extern u32 tl_a64_fail_is_active(void);
extern void tl_a64_trap(u64);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static tl_fn_ptr tl_ld_fn(const u8 *p){tl_fn_ptr v;memcpy(&v,p,sizeof(tl_fn_ptr));return v;}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}
static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static u64 tl_sub_u64(u64 a,u64 b){if(a<b){tl_a64_trap(5UL);}return a-b;}
static u64 tl_mul_u64(u64 a,u64 b){if(((a|b)>>32)!=0UL&&a!=0UL&&b>18446744073709551615UL/a){tl_a64_trap(5UL);}return a*b;}
static u64 tl_div_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a/b;}
static u64 tl_wadd_u64(u64 a,u64 b){return a+b;}
static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}
extern void tl_compiler_obj_elf__derive_clone__49a9880b(u8 *__ret, u8 *p0);
extern u64 tl_lang_int__cast_unsigned__6c098a96(i64 p0);
extern u64 tl_lang_int__copy__2010e18a(u8 *p0);
extern u8 tl_lang_int__copy__af80c049(u8 *p0);
extern u32 tl_lang_int__copy__c1452c4e(u8 *p0);
extern u8 tl_lang_int__eq__8cf1b47b(u8 *p0, u8 *p1);
extern u8 * tl_lang_ptr__add__00138e4c(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__02685ef0(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__0462161a(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__05e12f38(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__06671c82(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__06879b78(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__08ccd13c(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__0c74ea98(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__0ea39022(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__115c4f88(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__12cff264(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__13248446(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__15a54cac(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__1bb08a74(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__1bb39326(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__1e1e1992(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__24d7fad2(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__27bdc95a(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__28871510(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__2890d292(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__28eb8098(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__2e79bd5c(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__30fdcc64(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__48c89354(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__48ecb63e(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__4e61f97e(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__5a8a5cc2(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__5bc55b32(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__5bd72d60(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__6f1c913a(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__847a6752(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__91987c0c(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__9d65e9ba(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__a27121e4(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__b8844d5a(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__b8e36956(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__d5653472(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__e89ff5ce(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__cast__0035124f(u8 *p0);
extern u8 * tl_lang_ptr__dangling_mut__005758dc(void);
extern u8 * tl_lang_ptr__dangling_mut__023abfb2(void);
extern u8 * tl_lang_ptr__dangling_mut__8078388a(void);
extern void tl_lang_ptr__prim_store__045cc9c1(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__0c166fb0(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__2a6c3def(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__2ff68d49(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__58f0110f(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__80d5f98f(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__e1f0b7ef(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__with_mut__035aea0a(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__01220ead(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__05e30499(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__081b5411(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__0cda4113(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__0f061f9d(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__137258d3(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__18f65eb5(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__1d1f6195(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__224e0241(u8 *p0, u64 p1);
extern void tl_lang_ptr__write__2d1aa441(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__3671e7e7(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__367cfe75(u8 *p0, i32 p1);
extern void tl_lang_ptr__write__3698c83f(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__3d0b91cd(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__415da6a1(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__444dfd93(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__4870120b(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__5557ff8d(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__5f7f058b(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__64b35341(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__66627f95(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__6a823f2d(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__6d16689d(u8 *p0, u32 p1);
extern void tl_lang_ptr__write__7e5e781f(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__81a0c80b(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__88da9913(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__88f71421(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__8dd446b3(u8 *p0, u8 p1);
extern void tl_lang_ptr__write__aa162c25(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__b5f7959d(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__d2c733f7(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__ebfa45e7(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__f991934b(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__write__fdd9e7b3(u8 *p0, const u8 *p1);
extern u8 tl_lang_slice__eq__2eea22b7(const u8 *p0, const u8 *p1);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
extern void tl_lang_tok__slice_of__12cc0450(u8 *__ret, u8 *p0, u64 p1);
extern u8 * tl_std_alloc_alloc__alloc_array__003a28a2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__005bd25a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__00ae27aa(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__02629660(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__066625ce(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__06c3778a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__096fa1b2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__098fbc66(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__0a8b8f06(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__0be6d8c0(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__0d4733a6(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__11ed0896(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__1440f8d4(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__15580882(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__16f6305c(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__17233694(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__191abdc2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__1a5c022a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__1fa0ccb2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__2b45cef2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__2b78bf2a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__32b65474(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__3929729a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__3ac252b2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__40c31a3a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__501c12d6(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__58618792(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__659393c4(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__65c6ab0a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__6ba8f05a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__7250693e(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__7a7ce9fa(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__7efc82a2(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__81993094(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__8272db3a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__8afc908e(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__8ee3043a(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__b409b17e(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__bb090c82(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__e957dd86(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__eb82dcba(u64 p0);
extern u8 * tl_std_alloc_alloc__alloc_array__fd3dbc5a(u64 p0);
extern void tl_std_alloc_alloc__check_array_size(u64 p0, u64 p1);
extern u64 tl_std_alloc_alloc__checked_cap_add(u64 p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__019def26(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__0381e0bc(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__05730b92(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__06601bec(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__06c03904(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__0bf8563c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__0d90b790(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__14c78f50(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__16d1cf7c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__17682286(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__18435c74(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__197e0ce4(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__19dbe91a(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__1ef5658a(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__244ec692(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__26fc2e14(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__29efefb0(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__2df4a980(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__2ff8b3e6(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__3210348c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__34fe32d8(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__35caee0c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__370b03cc(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__3d827488(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__4432a99e(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__4b22a012(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__4ceada78(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__4e99e04c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__52500cac(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__553c79c6(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__64c75cb4(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__693f0518(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__6a351f0c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__706ce174(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__7fac4738(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__87215036(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__9a38ba5a(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__a86ce7cc(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__b2cdd686(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__bbd093d4(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__d2de251c(u8 *p0, u64 p1);
extern void tl_std_alloc_alloc__dealloc_array__d3ec4b0c(u8 *p0, u64 p1);
extern u64 tl_std_alloc_hashmap__len__ed86fca8(u8 *p0);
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
extern u8 * tl_std_ptr__as_ref_at__0a714922(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__0f5113fc(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__22ad7282(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__33482be2(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__5aa1625a(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__5f254e1c(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__89d221bc(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__bc432aec(u8 *p0, u64 p1);
extern u8 * tl_std_ptr__as_ref_at__e5089ff2(u8 *p0, u64 p1);
extern void tl_std_ptr__drop_prefix__4a95be72(u8 *p0, u64 p1);
extern void tl_std_ptr__drop_prefix__f8b267ee(u8 *p0, u64 p1);
extern void tl_std_ptr__move_nonoverlapping__02d5f4c7(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__02d84857(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__0627b359(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__066de637(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__06b4278f(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__09a15bf7(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__0d53cad9(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__0e789071(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__0eeb4bd1(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__0faa85f5(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__1019e335(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__152eefb7(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__17fca4dd(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__189c5b49(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__1b0198b1(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__20fc0339(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__21bc39bf(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__270a1f6f(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__28d56bf1(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__30e63487(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__4a6203f7(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__4b4b55ff(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__59fb99f5(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__5bedbb91(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__66dc5857(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__6c2f865d(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__6dbef0a5(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__75ed1421(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__7cbffe57(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__7ec1ad31(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__a7dff151(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__b819cd61(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__bba474cd(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__c771a227(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__cd02de2f(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__dcd08657(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__dfbec8cf(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__move_nonoverlapping__fb3cc981(u8 *p0, u8 *p1, u64 p2);
extern void tl_std_ptr__replace_at__ed870699(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
extern u8 tl_std_ptr__take_at__1c1b141b(u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__1c7ca61f(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__2144d9b5(u8 *__ret, u8 *p0, u64 p1);
extern u32 tl_std_ptr__take_at__22391e4d(u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__33d932ed(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__34b247bf(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__41473e3d(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__45ebc1e9(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__5063f37b(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__5d5e0e71(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__649aa13f(u8 *__ret, u8 *p0, u64 p1);
extern u64 tl_std_ptr__take_at__8f0b96a1(u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__dd7e660f(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__take_at__ed3929af(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_ptr__write_at__0427e0fc(u8 *p0, u64 p1, u8 p2);
extern void tl_std_ptr__write_at__7d4c77f0(u8 *p0, u64 p1, const u8 *p2);
u8 * tl_std_alloc_vec__as_ptr__130f2e9d(u8 *p0);
void tl_std_alloc_vec__as_slice__0fc2f43a(u8 *__ret, u8 *p0);
u64 tl_std_alloc_vec__capacity__072d12d4(u8 *p0);
void tl_std_alloc_vec__clear__9efdc444(u8 *p0);
void tl_std_alloc_vec__clear__c6dfb2b9(u8 *p0);
void tl_std_alloc_vec__clone__278fe49b(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__clone__d0c272a3(u8 *__ret, u8 *p0);
u8 tl_std_alloc_vec__contains__60004a1c(u8 *p0, u8 *p1);
u8 tl_std_alloc_vec__eq__0afa8d2f(u8 *p0, u8 *p1);
void tl_std_alloc_vec__extend_from_slice__76c92a68(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__filled__112787ff(u8 *__ret, u64 p0, u8 p1);
void tl_std_alloc_vec__filled__f1f8945d(u8 *__ret, u64 p0, u64 p1);
void tl_std_alloc_vec__filled__ff27fb35(u8 *__ret, u64 p0, u32 p1);
void tl_std_alloc_vec__get__172b88e9(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__1a37f335(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__21d8c3e1(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__535b1325(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__5aba6ed9(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__73aa0f91(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__ce5a0725(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__d420d4f9(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__get__f9ab98a1(u8 *__ret, u8 *p0, u64 p1);
void tl_std_alloc_vec__grow__06b808ea(u8 *p0);
void tl_std_alloc_vec__grow__0a801450(u8 *p0);
void tl_std_alloc_vec__grow__0ab2e96d(u8 *p0);
void tl_std_alloc_vec__grow__0ab47705(u8 *p0);
void tl_std_alloc_vec__grow__0b046db8(u8 *p0);
void tl_std_alloc_vec__grow__0c96aef9(u8 *p0);
void tl_std_alloc_vec__grow__0e1f66f4(u8 *p0);
void tl_std_alloc_vec__grow__10fe9200(u8 *p0);
void tl_std_alloc_vec__grow__1298ef91(u8 *p0);
void tl_std_alloc_vec__grow__1879d8f9(u8 *p0);
void tl_std_alloc_vec__grow__194a367d(u8 *p0);
void tl_std_alloc_vec__grow__1f50e0b4(u8 *p0);
void tl_std_alloc_vec__grow__2278e50d(u8 *p0);
void tl_std_alloc_vec__grow__2292c825(u8 *p0);
void tl_std_alloc_vec__grow__23e5ae60(u8 *p0);
void tl_std_alloc_vec__grow__263c06a3(u8 *p0);
void tl_std_alloc_vec__grow__26d1d1c5(u8 *p0);
void tl_std_alloc_vec__grow__2d90640f(u8 *p0);
void tl_std_alloc_vec__grow__2e4693dc(u8 *p0);
void tl_std_alloc_vec__grow__329e3543(u8 *p0);
void tl_std_alloc_vec__grow__3923dcc1(u8 *p0);
void tl_std_alloc_vec__grow__409fd122(u8 *p0);
void tl_std_alloc_vec__grow__45b73e10(u8 *p0);
void tl_std_alloc_vec__grow__5100f539(u8 *p0);
void tl_std_alloc_vec__grow__5b282113(u8 *p0);
void tl_std_alloc_vec__grow__6435a3c4(u8 *p0);
void tl_std_alloc_vec__grow__79e6b5cb(u8 *p0);
void tl_std_alloc_vec__grow__7b04567b(u8 *p0);
void tl_std_alloc_vec__grow__7f3d3522(u8 *p0);
void tl_std_alloc_vec__grow__81110c2e(u8 *p0);
void tl_std_alloc_vec__grow__895d99d9(u8 *p0);
void tl_std_alloc_vec__grow__9005b86b(u8 *p0);
void tl_std_alloc_vec__grow__926db003(u8 *p0);
void tl_std_alloc_vec__grow__96f6dba4(u8 *p0);
void tl_std_alloc_vec__grow__9986aa59(u8 *p0);
void tl_std_alloc_vec__grow__a7c6675d(u8 *p0);
void tl_std_alloc_vec__grow__b65e7cc7(u8 *p0);
void tl_std_alloc_vec__grow__bcded0d5(u8 *p0);
void tl_std_alloc_vec__grow__d72d0651(u8 *p0);
void tl_std_alloc_vec__grow__d8035515(u8 *p0);
void tl_std_alloc_vec__grow__e1692c24(u8 *p0);
void tl_std_alloc_vec__grow__fd8411a0(u8 *p0);
u8 tl_std_alloc_vec__is_empty__09232fd3(u8 *p0);
void tl_std_alloc_vec__last__8089f38b(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__new__035834f2(u8 *__ret);
void tl_std_alloc_vec__new__24f75f2b(u8 *__ret);
void tl_std_alloc_vec__new__3424ebb3(u8 *__ret);
void tl_std_alloc_vec__pop__44a1abbe(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__4667bf48(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__55cc4c7a(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__56143a80(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__7738d1e8(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__8240656a(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__844b7fb2(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__a0257656(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__a807cf8a(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__aa8243aa(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__d36f4d9c(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__e5757e38(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__pop__f1a1c082(u8 *__ret, u8 *p0);
void tl_std_alloc_vec__push__03f332be(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__06abe518(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__07253f7c(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__0a612a38(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__0fa1c4a6(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__129e3fda(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__133e7566(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__13d96250(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__141a3d4e(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__14e1e250(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__18e1735a(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__2e3f6650(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__2fbc39ae(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__304c0640(u8 *p0, u32 p1);
void tl_std_alloc_vec__push__321c57e4(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__3233183e(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__3558ac2c(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__36543de2(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__38ac178e(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__3924693e(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__3ae8a20e(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__3d4570e4(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__4176e1c2(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__4292fc6c(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__4bfc7006(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__52a942f8(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__597fdae8(u8 *p0, i32 p1);
void tl_std_alloc_vec__push__5df73670(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__69816026(u8 *p0, u8 p1);
void tl_std_alloc_vec__push__7a955184(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__84cc90ce(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__86064fe8(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__8aa17c08(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__8da6b338(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__94615718(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__b61f2b1e(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__b83ad858(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__bccde0c0(u8 *p0, u64 p1);
void tl_std_alloc_vec__push__c0e91250(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__c9967bfa(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__ca969e22(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__ccef0f16(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__d525e6c8(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__push__f02329f6(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__reserve__0246fa3f(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__04706ee9(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__068b0f21(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__0865509f(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__10e88ed6(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__128799d9(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__1920897d(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__1c02cf91(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__1dcf2670(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__26628c8c(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__28c33d0d(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__28e821b2(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__293d0416(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__31d4fe53(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__32b19252(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__3357a407(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__36ba8c31(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__3b2693cb(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__3bab5de5(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__3bad0176(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__3ee88f15(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__3f13abda(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__43121957(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__438c9d0d(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__4a3f3d02(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__4ea44374(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__545c80aa(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__5a50730c(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__61632475(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__6174b995(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__6e5bf634(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__72cf545d(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__73ab1db7(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__7d6fe558(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__89ffd59a(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__9736e3ca(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__a0dc6f30(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__a4d068fa(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__d87dc018(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__e0ca52c2(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__f0b67a4a(u8 *p0, u64 p1);
void tl_std_alloc_vec__reserve__f2045279(u8 *p0, u64 p1);
void tl_std_alloc_vec__swap__f31d6062(u8 *p0, u64 p1, u64 p2);
void tl_std_alloc_vec__update__033dfa8b(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__035efeb6(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__17600f7c(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__21f3beda(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__285a3975(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__2d26b240(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__339dfbf8(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__4f17977c(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__5f67b794(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__67d0f74d(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__6b69a994(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__729fc68d(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__9d55fcc3(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__dab4781d(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__e888e258(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__f3a91a87(u8 *p0, u64 p1, const u8 *p2);
void tl_std_alloc_vec__update__fbc0822a(u8 *p0, u64 p1, const u8 *p2);
i64 tl_std_alloc_vec__update_slice__1fbabe96(u8 *p0, const u8 *p1);
void tl_std_alloc_vec__with_capacity__01c5045f(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__01d68fda(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__08689df3(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__0ef92958(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__19da1255(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__23030103(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__299e689e(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__2abe86f4(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__2d154f73(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__32f9df12(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__3457ff70(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__345b70fd(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__4db53b65(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__5074e4c9(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__597fbe62(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__5aa38c25(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__5fdfa3b3(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__61daeb2c(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__6fc0efd9(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__76db62ff(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__8510fbc4(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__93f14b58(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__968eede1(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__c02beeae(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__c4a24a32(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__cb3a6db6(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__cc061fec(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__cd81e3c4(u8 *__ret, u64 p0);
void tl_std_alloc_vec__with_capacity__f2114935(u8 *__ret, u64 p0);
i64 tl_std_alloc_vec__with_mut_slice_raw__7430c432(u8 *p0, u64 p1, const u8 *p2);

/* <std::alloc::vec::Vec<u8>>::as_ptr<u8> */
u8 * tl_std_alloc_vec__as_ptr__130f2e9d(u8 *p0){
 return tl_lang_ptr__cast__0035124f(tl_ld_ptr(p0));
}
/* <std::alloc::vec::Vec<i32>>::as_slice<i32> */
void tl_std_alloc_vec__as_slice__0fc2f43a(u8 *__ret, u8 *p0){
 u8 *v8=0;
 u64 v1[2],v11[2];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 tl_st_ptr((u8*)v1,(u8*)(tl_usize)16UL);
 tl_st_u64((u8*)v1+8,0UL);
 goto L1;
L0:;
 v8=tl_lang_ptr__cast__0035124f(tl_ld_ptr(p0));
 tl_lang_tok__slice_of__12cc0450((u8*)v11,v8,tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove((u8*)v1,(u8*)v11,16u);
L1:;
 tl_memcpy(__ret,(u8*)v1,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedFile>>::capacity<compiler::driver::workspace::LoadedFile> */
u64 tl_std_alloc_vec__capacity__072d12d4(u8 *p0){
 return tl_ld_u64(tl_ptr_add(p0,8UL));
}
/* <std::alloc::vec::Vec<u8>>::clear<u8> */
void tl_std_alloc_vec__clear__9efdc444(u8 *p0){
 tl_std_ptr__drop_prefix__4a95be72(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_st_u64(tl_ptr_add(p0,16UL),0UL);
 return;
}
/* <std::alloc::vec::Vec<usize>>::clear<usize> */
void tl_std_alloc_vec__clear__c6dfb2b9(u8 *p0){
 tl_std_ptr__drop_prefix__f8b267ee(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_st_u64(tl_ptr_add(p0,16UL),0UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::obj::elf::ObjSymbol> as Clone>::clone<compiler::obj::elf::ObjSymbol> */
void tl_std_alloc_vec__clone__278fe49b(u8 *__ret, u8 *p0){
 u64 v6=0,v9=0;
 u8 *v13=0;
 u64 v1[3],v4[3],v16[13],v17[13];
 tl_std_alloc_vec__with_capacity__299e689e((u8*)v4,tl_ld_u64(tl_ptr_add(p0,16UL)));
 if(tl_a64_fail_is_active()) goto L0;
 tl_memmove((u8*)v1,(u8*)v4,24u);
 v6=0UL;
 v9=tl_ld_u64(tl_ptr_add(p0,16UL));
L1:;
 if((v6)>=(v9)) goto L3;
 v13=tl_std_ptr__as_ref_at__0a714922(tl_ld_ptr(p0),v6);
 if(tl_a64_fail_is_active()) goto L0;
 tl_compiler_obj_elf__derive_clone__49a9880b((u8*)v16,v13);
 if(tl_a64_fail_is_active()) goto L0;
 tl_memmove((u8*)v17,(u8*)v16,104u);
 tl_std_alloc_vec__push__129e3fda((u8*)v1,(u8*)v17);
 if(tl_a64_fail_is_active()) goto L0;
 v6=tl_wadd_u64(v6,1UL);
 goto L1;
L3:;
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<u8> as Clone>::clone<u8> */
void tl_std_alloc_vec__clone__d0c272a3(u8 *__ret, u8 *p0){
 u8 v16=0;
 u64 v6=0,v9=0;
 u8 *v13=0;
 u64 v1[3],v4[3];
 tl_std_alloc_vec__with_capacity__08689df3((u8*)v4,tl_ld_u64(tl_ptr_add(p0,16UL)));
 if(tl_a64_fail_is_active()) goto L0;
 tl_memmove((u8*)v1,(u8*)v4,24u);
 v6=0UL;
 v9=tl_ld_u64(tl_ptr_add(p0,16UL));
L1:;
 if((v6)>=(v9)) goto L3;
 v13=tl_std_ptr__as_ref_at__bc432aec(tl_ld_ptr(p0),v6);
 if(tl_a64_fail_is_active()) goto L0;
 v16=tl_lang_int__copy__af80c049(v13);
 if(tl_a64_fail_is_active()) goto L0;
 tl_std_alloc_vec__push__69816026((u8*)v1,v16);
 if(tl_a64_fail_is_active()) goto L0;
 v6=tl_wadd_u64(v6,1UL);
 goto L1;
L3:;
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<u8>>::contains<u8> */
u8 tl_std_alloc_vec__contains__60004a1c(u8 *p0, u8 *p1){
 u64 v3=0,v6=0;
 u8 *v12=0;
 v3=0UL;
 v6=tl_ld_u64(tl_ptr_add(p0,16UL));
L0:;
 if((v3)>=(v6)) goto L2;
 v12=tl_std_ptr__as_ref_at__bc432aec(tl_ld_ptr(p0),v3);
 if((tl_lang_int__eq__8cf1b47b(v12,p1))==0u) goto L3;
 return ((u8)1u);
L3:;
 v3=tl_wadd_u64(v3,1UL);
 goto L0;
L2:;
 return ((u8)0u);
}
/* <std::alloc::vec::Vec<u8> as Eq>::eq<u8> */
u8 tl_std_alloc_vec__eq__0afa8d2f(u8 *p0, u8 *p1){
 u64 v4[2],v7[2],v8[2];
 tl_std_alloc_vec__as_slice__0fc2f43a((u8*)v4,p0);
 tl_memmove((u8*)v8,(u8*)v4,16u);
 tl_std_alloc_vec__as_slice__0fc2f43a((u8*)v7,p1);
 return tl_lang_slice__eq__2eea22b7((u8*)v8,(u8*)v7);
}
/* <std::alloc::vec::Vec<u8>>::extend_from_slice<u8> */
void tl_std_alloc_vec__extend_from_slice__76c92a68(u8 *p0, const u8 *p1){
 u8 v18=0;
 u64 v2=0,v6=0,v8=0,v9=0,v14=0;
 u8 *v15=0,*v19=0,*v21=0;
 u64 v1[2];
 tl_memcpy(v1,p1,16u);
 v2=tl_lang_slice__len__1de54fcb((u8*)v1);
 tl_std_alloc_vec__reserve__3bad0176(p0,v2);
 v6=0UL;
 v8=tl_lang_slice__len__1de54fcb((u8*)v1);
L0:;
 if((v6)>=(v8)) goto L2;
 v9=v6;
 v19=tl_ld_ptr(p0);
 v14=tl_ld_u64(tl_ptr_add(p0,16UL));
 v15=tl_ld_ptr((u8*)v1);
 tl_bounds((u64)(v9),tl_ld_u64((u8*)v1+8));
 v18=tl_lang_int__copy__af80c049(tl_ptr_add(v15,(u64)(v9)*1UL));
 tl_std_ptr__write_at__0427e0fc(v19,v14,v18);
 v21=tl_ptr_add(p0,16UL);
 tl_st_u64(v21,tl_add_u64(tl_ld_u64(v21),1UL));
 v6=tl_wadd_u64(v6,1UL);
 goto L0;
L2:;
 return;
}
/* <std::alloc::vec::Vec<u8>>::filled<u8> */
void tl_std_alloc_vec__filled__112787ff(u8 *__ret, u64 p0, u8 p1){
 u8 v1=0,v9=0;
 u64 v5=0,v6=0;
 u64 v2[3],v3[3];
 v1=p1;
 tl_std_alloc_vec__with_capacity__08689df3((u8*)v3,p0);
 tl_memmove((u8*)v2,(u8*)v3,24u);
 v5=0UL;
 v6=p0;
L0:;
 if((v5)>=(v6)) goto L2;
 v9=tl_lang_int__copy__af80c049((u8*)&v1);
 tl_std_alloc_vec__push__69816026((u8*)v2,v9);
 v5=tl_wadd_u64(v5,1UL);
 goto L0;
L2:;
 tl_memcpy(__ret,(u8*)v2,24u);
 return;
}
/* <std::alloc::vec::Vec<usize>>::filled<usize> */
void tl_std_alloc_vec__filled__f1f8945d(u8 *__ret, u64 p0, u64 p1){
 u64 v1=0,v5=0,v6=0,v9=0;
 u64 v2[3],v3[3];
 v1=p1;
 tl_std_alloc_vec__with_capacity__0ef92958((u8*)v3,p0);
 tl_memmove((u8*)v2,(u8*)v3,24u);
 v5=0UL;
 v6=p0;
L0:;
 if((v5)>=(v6)) goto L2;
 v9=tl_lang_int__copy__2010e18a((u8*)&v1);
 tl_std_alloc_vec__push__bccde0c0((u8*)v2,v9);
 v5=tl_wadd_u64(v5,1UL);
 goto L0;
L2:;
 tl_memcpy(__ret,(u8*)v2,24u);
 return;
}
/* <std::alloc::vec::Vec<u32>>::filled<u32> */
void tl_std_alloc_vec__filled__ff27fb35(u8 *__ret, u64 p0, u32 p1){
 u32 v1=0,v9=0;
 u64 v5=0,v6=0;
 u64 v2[3],v3[3];
 v1=p1;
 tl_std_alloc_vec__with_capacity__3457ff70((u8*)v3,p0);
 tl_memmove((u8*)v2,(u8*)v3,24u);
 v5=0UL;
 v6=p0;
L0:;
 if((v5)>=(v6)) goto L2;
 v9=tl_lang_int__copy__c1452c4e((u8*)&v1);
 tl_std_alloc_vec__push__304c0640((u8*)v2,v9);
 v5=tl_wadd_u64(v5,1UL);
 goto L0;
L2:;
 tl_memcpy(__ret,(u8*)v2,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::AttrAst>>::get<compiler::front::parse::AttrAst> */
void tl_std_alloc_vec__get__172b88e9(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__22ad7282(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Item>>::get<compiler::front::parse::Item> */
void tl_std_alloc_vec__get__1a37f335(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__33482be2(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::HandlerArm>>::get<compiler::front::parse::HandlerArm> */
void tl_std_alloc_vec__get__21d8c3e1(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__5f254e1c(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TypeAst>>::get<compiler::front::parse::TypeAst> */
void tl_std_alloc_vec__get__535b1325(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__89d221bc(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Stmt>>::get<compiler::front::parse::Stmt> */
void tl_std_alloc_vec__get__5aba6ed9(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__0f5113fc(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Block>>::get<compiler::front::parse::Block> */
void tl_std_alloc_vec__get__73aa0f91(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__5aa1625a(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::MatchArm>>::get<compiler::front::parse::MatchArm> */
void tl_std_alloc_vec__get__ce5a0725(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__0a714922(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Pat>>::get<compiler::front::parse::Pat> */
void tl_std_alloc_vec__get__d420d4f9(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__e5089ff2(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<u8>>::get<u8> */
void tl_std_alloc_vec__get__f9ab98a1(u8 *__ret, u8 *p0, u64 p1){
 u64 v2[2];
 if((((u8)((p1)<(tl_ld_u64(tl_ptr_add(p0,16UL)))?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_ptr(tl_ptr_add((u8*)v2,8UL),tl_std_ptr__as_ref_at__bc432aec(tl_ld_ptr(p0),p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <std::alloc::vec::Vec<(std::alloc::string::String, std::alloc::string::String, std::alloc::string::String)>>::grow<(std::alloc::string::String, std::alloc::string::String, std::alloc::string::String)> */
void tl_std_alloc_vec__grow__06b808ea(u8 *p0){
 tl_std_alloc_vec__reserve__438c9d0d(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::passes::plugin_wire::LiveSlotInfo>>::grow<compiler::passes::plugin_wire::LiveSlotInfo> */
void tl_std_alloc_vec__grow__0a801450(u8 *p0){
 tl_std_alloc_vec__reserve__6174b995(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::FieldPatAst>>::grow<compiler::front::parse::FieldPatAst> */
void tl_std_alloc_vec__grow__0ab2e96d(u8 *p0){
 tl_std_alloc_vec__reserve__3f13abda(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<std::alloc::vec::Vec<usize>>>::grow<std::alloc::vec::Vec<usize>> */
void tl_std_alloc_vec__grow__0ab47705(u8 *p0){
 tl_std_alloc_vec__reserve__068b0f21(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlive>>::grow<compiler::driver::a64_lower::PeepSlive> */
void tl_std_alloc_vec__grow__0b046db8(u8 *p0){
 tl_std_alloc_vec__reserve__1920897d(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<bool>>::grow<bool> */
void tl_std_alloc_vec__grow__0c96aef9(u8 *p0){
 tl_std_alloc_vec__reserve__3bad0176(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::ArgAst>>::grow<compiler::front::parse::ArgAst> */
void tl_std_alloc_vec__grow__0e1f66f4(u8 *p0){
 tl_std_alloc_vec__reserve__1c02cf91(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::GenericParamAst>>::grow<compiler::front::parse::GenericParamAst> */
void tl_std_alloc_vec__grow__10fe9200(u8 *p0){
 tl_std_alloc_vec__reserve__28c33d0d(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CVal>>::grow<compiler::driver::c_lower::CVal> */
void tl_std_alloc_vec__grow__1298ef91(u8 *p0){
 tl_std_alloc_vec__reserve__61632475(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::CalcStep>>::grow<compiler::front::parse::CalcStep> */
void tl_std_alloc_vec__grow__1879d8f9(u8 *p0){
 tl_std_alloc_vec__reserve__89ffd59a(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::GenericPathSeg>>::grow<compiler::front::parse::GenericPathSeg> */
void tl_std_alloc_vec__grow__194a367d(u8 *p0){
 tl_std_alloc_vec__reserve__28e821b2(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<(u32, u32)>>::grow<(u32, u32)> */
void tl_std_alloc_vec__grow__1f50e0b4(u8 *p0){
 tl_std_alloc_vec__reserve__7d6fe558(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedCrate>>::grow<compiler::driver::workspace::LoadedCrate> */
void tl_std_alloc_vec__grow__2278e50d(u8 *p0){
 tl_std_alloc_vec__reserve__545c80aa(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::UseTree>>::grow<compiler::front::parse::UseTree> */
void tl_std_alloc_vec__grow__2292c825(u8 *p0){
 tl_std_alloc_vec__reserve__3ee88f15(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TraitMember>>::grow<compiler::front::parse::TraitMember> */
void tl_std_alloc_vec__grow__23e5ae60(u8 *p0){
 tl_std_alloc_vec__reserve__3bab5de5(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::LoanSourceAst>>::grow<compiler::front::parse::LoanSourceAst> */
void tl_std_alloc_vec__grow__263c06a3(u8 *p0){
 tl_std_alloc_vec__reserve__26628c8c(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<(std::alloc::string::String, compiler::driver::a64_lower::LoweredVal)>>::grow<(std::alloc::string::String, compiler::driver::a64_lower::LoweredVal)> */
void tl_std_alloc_vec__grow__26d1d1c5(u8 *p0){
 tl_std_alloc_vec__reserve__31d4fe53(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<std::alloc::arena::Id<compiler::front::parse::Pat>>>::grow<std::alloc::arena::Id<compiler::front::parse::Pat>> */
void tl_std_alloc_vec__grow__2d90640f(u8 *p0){
 tl_std_alloc_vec__reserve__0865509f(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoExtraFile>>::grow<compiler::driver::a64_mono::MonoExtraFile> */
void tl_std_alloc_vec__grow__2e4693dc(u8 *p0){
 tl_std_alloc_vec__reserve__f2045279(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Pat>>::grow<compiler::front::parse::Pat> */
void tl_std_alloc_vec__grow__329e3543(u8 *p0){
 tl_std_alloc_vec__reserve__4ea44374(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::EffectMember>>::grow<compiler::front::parse::EffectMember> */
void tl_std_alloc_vec__grow__3923dcc1(u8 *p0){
 tl_std_alloc_vec__reserve__e0ca52c2(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFnInst>>::grow<compiler::driver::a64_mono::MonoFnInst> */
void tl_std_alloc_vec__grow__409fd122(u8 *p0){
 tl_std_alloc_vec__reserve__73ab1db7(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::WherePredAst>>::grow<compiler::front::parse::WherePredAst> */
void tl_std_alloc_vec__grow__45b73e10(u8 *p0){
 tl_std_alloc_vec__reserve__f0b67a4a(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::CostLineAst>>::grow<compiler::front::lex::CostLineAst> */
void tl_std_alloc_vec__grow__5100f539(u8 *p0){
 tl_std_alloc_vec__reserve__293d0416(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoTy>>::grow<compiler::driver::a64_mono::MonoTy> */
void tl_std_alloc_vec__grow__5b282113(u8 *p0){
 tl_std_alloc_vec__reserve__3b2693cb(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::PatElem>>::grow<compiler::front::parse::PatElem> */
void tl_std_alloc_vec__grow__6435a3c4(u8 *p0){
 tl_std_alloc_vec__reserve__128799d9(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Clause>>::grow<compiler::front::parse::Clause> */
void tl_std_alloc_vec__grow__79e6b5cb(u8 *p0){
 tl_std_alloc_vec__reserve__6e5bf634(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::obj::elf::ObjSymbol>>::grow<compiler::obj::elf::ObjSymbol> */
void tl_std_alloc_vec__grow__7b04567b(u8 *p0){
 tl_std_alloc_vec__reserve__d87dc018(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::HandlerArm>>::grow<compiler::front::parse::HandlerArm> */
void tl_std_alloc_vec__grow__7f3d3522(u8 *p0){
 tl_std_alloc_vec__reserve__3357a407(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LoweredVal>>::grow<compiler::driver::a64_lower::LoweredVal> */
void tl_std_alloc_vec__grow__81110c2e(u8 *p0){
 tl_std_alloc_vec__reserve__43121957(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::VariantAst>>::grow<compiler::front::parse::VariantAst> */
void tl_std_alloc_vec__grow__895d99d9(u8 *p0){
 tl_std_alloc_vec__reserve__10e88ed6(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::FmtPiece>>::grow<compiler::front::lex::FmtPiece> */
void tl_std_alloc_vec__grow__9005b86b(u8 *p0){
 tl_std_alloc_vec__reserve__5a50730c(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::DepSpec>>::grow<compiler::driver::workspace::DepSpec> */
void tl_std_alloc_vec__grow__926db003(u8 *p0){
 tl_std_alloc_vec__reserve__1dcf2670(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFile>>::grow<compiler::driver::a64_mono::MonoFile> */
void tl_std_alloc_vec__grow__96f6dba4(u8 *p0){
 tl_std_alloc_vec__reserve__36ba8c31(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Expr>>::grow<compiler::front::parse::Expr> */
void tl_std_alloc_vec__grow__9986aa59(u8 *p0){
 tl_std_alloc_vec__reserve__0246fa3f(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::EmittedFun>>::grow<machine::a64::emit::EmittedFun> */
void tl_std_alloc_vec__grow__a7c6675d(u8 *p0){
 tl_std_alloc_vec__reserve__9736e3ca(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlot>>::grow<compiler::driver::a64_lower::PeepSlot> */
void tl_std_alloc_vec__grow__b65e7cc7(u8 *p0){
 tl_std_alloc_vec__reserve__a0dc6f30(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<usize>>::grow<usize> */
void tl_std_alloc_vec__grow__bcded0d5(u8 *p0){
 tl_std_alloc_vec__reserve__4a3f3d02(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CEmitFn>>::grow<compiler::driver::c_lower::CEmitFn> */
void tl_std_alloc_vec__grow__d72d0651(u8 *p0){
 tl_std_alloc_vec__reserve__a4d068fa(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::CratePlanNode>>::grow<compiler::driver::workspace::CratePlanNode> */
void tl_std_alloc_vec__grow__d8035515(u8 *p0){
 tl_std_alloc_vec__reserve__32b19252(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedFile>>::grow<compiler::driver::workspace::LoadedFile> */
void tl_std_alloc_vec__grow__e1692c24(u8 *p0){
 tl_std_alloc_vec__reserve__04706ee9(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TupleFieldAst>>::grow<compiler::front::parse::TupleFieldAst> */
void tl_std_alloc_vec__grow__fd8411a0(u8 *p0){
 tl_std_alloc_vec__reserve__72cf545d(p0,1UL);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::CostEntry>>::is_empty<compiler::front::lex::CostEntry> */
u8 tl_std_alloc_vec__is_empty__09232fd3(u8 *p0){
 u64 v3=0;
 v3=tl_std_alloc_hashmap__len__ed86fca8(p0);
 return (u8)((v3)==(0UL)?1u:0u);
}
/* <std::alloc::vec::Vec<u8>>::last<u8> */
void tl_std_alloc_vec__last__8089f38b(u8 *__ret, u8 *p0){
 u64 v9=0;
 u64 v1[2],v12[2];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,16u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v9=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,16UL)),1UL);
 tl_std_alloc_vec__get__f9ab98a1((u8*)v12,p0,v9);
 tl_memmove((u8*)v1,(u8*)v12,16u);
L1:;
 tl_memcpy(__ret,(u8*)v1,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoExtraFile>>::new<compiler::driver::a64_mono::MonoExtraFile> */
void tl_std_alloc_vec__new__035834f2(u8 *__ret){
 u8 *v0=0;
 u64 v1[3];
 v0=tl_lang_ptr__dangling_mut__023abfb2();
 memset((u8*)v1,0,24u);
 tl_st_ptr((u8*)v1,v0);
 tl_st_u64(tl_ptr_add((u8*)v1,8UL),0UL);
 tl_st_u64(tl_ptr_add((u8*)v1,16UL),0UL);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::vec::Vec<i32>>::new<i32> */
void tl_std_alloc_vec__new__24f75f2b(u8 *__ret){
 u8 *v0=0;
 u64 v1[3];
 v0=tl_lang_ptr__dangling_mut__005758dc();
 memset((u8*)v1,0,24u);
 tl_st_ptr((u8*)v1,v0);
 tl_st_u64(tl_ptr_add((u8*)v1,8UL),0UL);
 tl_st_u64(tl_ptr_add((u8*)v1,16UL),0UL);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::vec::Vec<bool>>::new<bool> */
void tl_std_alloc_vec__new__3424ebb3(u8 *__ret){
 u8 *v0=0;
 u64 v1[3];
 v0=tl_lang_ptr__dangling_mut__8078388a();
 memset((u8*)v1,0,24u);
 tl_st_ptr((u8*)v1,v0);
 tl_st_u64(tl_ptr_add((u8*)v1,8UL),0UL);
 tl_st_u64(tl_ptr_add((u8*)v1,16UL),0UL);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::vec::Vec<(u32, u32, usize)>>::pop<(u32, u32, usize)> */
void tl_std_alloc_vec__pop__44a1abbe(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[3],v14[2];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,24u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,24u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__5d5e0e71((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,16u);
L1:;
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::vec::Vec<usize>>::pop<usize> */
void tl_std_alloc_vec__pop__4667bf48(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[2];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,16u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,16u);
 tl_st_u32((u8*)v1,1u);
 tl_st_u64(tl_ptr_add((u8*)v1,8UL),tl_std_ptr__take_at__8f0b96a1(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL))));
L1:;
 tl_memcpy(__ret,(u8*)v1,16u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Item>>::pop<compiler::front::parse::Item> */
void tl_std_alloc_vec__pop__55cc4c7a(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[70],v14[69];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,560u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,560u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__1c7ca61f((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,552u);
L1:;
 tl_memcpy(__ret,(u8*)v1,560u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CLocal>>::pop<compiler::driver::c_lower::CLocal> */
void tl_std_alloc_vec__pop__56143a80(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[10],v14[9];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,80u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,80u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__45ebc1e9((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,72u);
L1:;
 tl_memcpy(__ret,(u8*)v1,80u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CLoop>>::pop<compiler::driver::c_lower::CLoop> */
void tl_std_alloc_vec__pop__7738d1e8(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[11],v14[10];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,88u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,88u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__2144d9b5((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,80u);
L1:;
 tl_memcpy(__ret,(u8*)v1,88u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LoopEntry>>::pop<compiler::driver::a64_lower::LoopEntry> */
void tl_std_alloc_vec__pop__8240656a(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[15],v14[14];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,120u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,120u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__ed3929af((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,112u);
L1:;
 tl_memcpy(__ret,(u8*)v1,120u);
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::EmittedFun>>::pop<machine::a64::emit::EmittedFun> */
void tl_std_alloc_vec__pop__844b7fb2(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[37],v14[36];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,296u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,296u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__649aa13f((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,288u);
L1:;
 tl_memcpy(__ret,(u8*)v1,296u);
 return;
}
/* <std::alloc::vec::Vec<std::alloc::string::String>>::pop<std::alloc::string::String> */
void tl_std_alloc_vec__pop__a0257656(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[4],v14[3];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,32u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,32u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__5063f37b((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,24u);
L1:;
 tl_memcpy(__ret,(u8*)v1,32u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::CratePlanNode>>::pop<compiler::driver::workspace::CratePlanNode> */
void tl_std_alloc_vec__pop__a807cf8a(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[81],v14[80];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,648u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,648u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__34b247bf((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,640u);
L1:;
 tl_memcpy(__ret,(u8*)v1,648u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::FailFrameEntry>>::pop<compiler::driver::a64_lower::FailFrameEntry> */
void tl_std_alloc_vec__pop__aa8243aa(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[6],v14[5];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,48u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,48u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__41473e3d((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,40u);
L1:;
 tl_memcpy(__ret,(u8*)v1,48u);
 return;
}
/* <std::alloc::vec::Vec<u32>>::pop<u32> */
void tl_std_alloc_vec__pop__d36f4d9c(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[1];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,8u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,8u);
 tl_st_u32((u8*)v1,1u);
 tl_st_u32(tl_ptr_add((u8*)v1,4UL),tl_std_ptr__take_at__22391e4d(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL))));
L1:;
 tl_memcpy(__ret,(u8*)v1,8u);
 return;
}
/* <std::alloc::vec::Vec<u8>>::pop<u8> */
void tl_std_alloc_vec__pop__e5757e38(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[1];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,8u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,8u);
 tl_st_u32((u8*)v1,1u);
 tl_st_u8(tl_ptr_add((u8*)v1,4UL),tl_std_ptr__take_at__1c1b141b(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL))));
L1:;
 tl_memcpy(__ret,(u8*)v1,8u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LocalEntry>>::pop<compiler::driver::a64_lower::LocalEntry> */
void tl_std_alloc_vec__pop__f1a1c082(u8 *__ret, u8 *p0){
 u8 *v7=0;
 u64 v1[7],v14[6];
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(0UL)?1u:0u)))==0u) goto L0;
 memset((u8*)v1,0,56u);
 tl_st_u32((u8*)v1,0u);
 goto L1;
L0:;
 v7=tl_ptr_add(p0,16UL);
 tl_st_u64(v7,tl_sub_u64(tl_ld_u64(v7),1UL));
 memset((u8*)v1,0,56u);
 tl_st_u32((u8*)v1,1u);
 tl_std_ptr__take_at__33d932ed((u8*)v14,tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_memmove(tl_ptr_add((u8*)v1,8UL),(u8*)v14,48u);
L1:;
 tl_memcpy(__ret,(u8*)v1,56u);
 return;
}
/* <std::alloc::vec::Vec<compiler::passes::plugin_wire::LiveSlotInfo>>::push<compiler::passes::plugin_wire::LiveSlotInfo> */
void tl_std_alloc_vec__push__03f332be(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[4];
 tl_memcpy(v1,p1,32u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__0a801450(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__0c74ea98(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__2ff68d49(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepDse>>::push<compiler::driver::a64_lower::PeepDse> */
void tl_std_alloc_vec__push__06abe518(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[1];
 tl_memcpy(v1,p1,8u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__1f50e0b4(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__05e12f38(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__1d1f6195(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::ExportedItem>>::push<compiler::driver::workspace::ExportedItem> */
void tl_std_alloc_vec__push__07253f7c(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[9];
 tl_memcpy(v1,p1,72u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__06b808ea(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__115c4f88(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__05e30499(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Expr>>::push<compiler::front::parse::Expr> */
void tl_std_alloc_vec__push__0a612a38(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[22];
 tl_memcpy(v1,p1,176u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__9986aa59(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__a27121e4(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__01220ead(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlive>>::push<compiler::driver::a64_lower::PeepSlive> */
void tl_std_alloc_vec__push__0fa1c4a6(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[2];
 tl_memcpy(v1,p1,16u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__0b046db8(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__00138e4c(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__081b5411(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::EffectRefAst>>::push<compiler::front::parse::EffectRefAst> */
void tl_std_alloc_vec__push__129e3fda(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[13];
 tl_memcpy(v1,p1,104u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__7b04567b(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__1e1e1992(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__64b35341(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::PatElem>>::push<compiler::front::parse::PatElem> */
void tl_std_alloc_vec__push__133e7566(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[4];
 tl_memcpy(v1,p1,32u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__6435a3c4(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__0c74ea98(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__2ff68d49(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CVal>>::push<compiler::driver::c_lower::CVal> */
void tl_std_alloc_vec__push__13d96250(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[2];
 tl_memcpy(v1,p1,16u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__1298ef91(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__00138e4c(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__081b5411(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::FmtHoleSeg>>::push<compiler::front::lex::FmtHoleSeg> */
void tl_std_alloc_vec__push__141a3d4e(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[3];
 tl_memcpy(v1,p1,20u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__0e1f66f4(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__06879b78(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__d2c733f7(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::QuantBinder>>::push<compiler::front::parse::QuantBinder> */
void tl_std_alloc_vec__push__14e1e250(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[3];
 tl_memcpy(v1,p1,24u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__b65e7cc7(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__28871510(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__80d5f98f(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::Span>>::push<compiler::front::lex::Span> */
void tl_std_alloc_vec__push__18e1735a(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[2];
 tl_memcpy(v1,p1,12u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__81110c2e(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__6f1c913a(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__0c166fb0(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::CratePlanNode>>::push<compiler::driver::workspace::CratePlanNode> */
void tl_std_alloc_vec__push__2e3f6650(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[80];
 tl_memcpy(v1,p1,640u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__d8035515(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__0462161a(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__fdd9e7b3(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFnInst>>::push<compiler::driver::a64_mono::MonoFnInst> */
void tl_std_alloc_vec__push__2fbc39ae(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[26];
 tl_memcpy(v1,p1,208u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__409fd122(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__91987c0c(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__4870120b(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<u32>>::push<u32> */
void tl_std_alloc_vec__push__304c0640(u8 *p0, u32 p1){
 u8 *v13=0,*v15=0;
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__2d90640f(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__1bb08a74(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__6d16689d(v13,p1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Block>>::push<compiler::front::parse::Block> */
void tl_std_alloc_vec__push__321c57e4(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[4];
 tl_memcpy(v1,p1,28u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__263c06a3(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__08ccd13c(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__66627f95(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TypeAst>>::push<compiler::front::parse::TypeAst> */
void tl_std_alloc_vec__push__3233183e(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[15];
 tl_memcpy(v1,p1,120u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__10fe9200(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__847a6752(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__415da6a1(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Clause>>::push<compiler::front::parse::Clause> */
void tl_std_alloc_vec__push__3558ac2c(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[20];
 tl_memcpy(v1,p1,160u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__79e6b5cb(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__1bb39326(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__81a0c80b(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::passes::plugin_wire::CallSiteFrameInfo>>::push<compiler::passes::plugin_wire::CallSiteFrameInfo> */
void tl_std_alloc_vec__push__36543de2(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[8];
 tl_memcpy(v1,p1,64u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__194a367d(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__06671c82(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__5f7f058b(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFieldLayout>>::push<compiler::driver::a64_mono::MonoFieldLayout> */
void tl_std_alloc_vec__push__38ac178e(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[6];
 tl_memcpy(v1,p1,48u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__926db003(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__4e61f97e(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__58f0110f(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::passes::plugin_wire::FunFrameLayout>>::push<compiler::passes::plugin_wire::FunFrameLayout> */
void tl_std_alloc_vec__push__3924693e(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[10];
 tl_memcpy(v1,p1,80u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__5b282113(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__48ecb63e(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__e1f0b7ef(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::FStringLit>>::push<compiler::front::lex::FStringLit> */
void tl_std_alloc_vec__push__3ae8a20e(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[5];
 tl_memcpy(v1,p1,40u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__26d1d1c5(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__12cff264(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__045cc9c1(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Pat>>::push<compiler::front::parse::Pat> */
void tl_std_alloc_vec__push__3d4570e4(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[32];
 tl_memcpy(v1,p1,256u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__329e3543(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__5bd72d60(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__88f71421(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TraitMember>>::push<compiler::front::parse::TraitMember> */
void tl_std_alloc_vec__push__4176e1c2(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[69];
 tl_memcpy(v1,p1,552u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__23e5ae60(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__24d7fad2(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__2d1aa441(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<std::alloc::vec::Vec<std::alloc::arena::Id<compiler::front::parse::Block>>>>::push<std::alloc::vec::Vec<std::alloc::arena::Id<compiler::front::parse::Block>>> */
void tl_std_alloc_vec__push__4292fc6c(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[3];
 tl_memcpy(v1,p1,24u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__0ab47705(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__28871510(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__80d5f98f(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFile>>::push<compiler::driver::a64_mono::MonoFile> */
void tl_std_alloc_vec__push__4bfc7006(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[23];
 tl_memcpy(v1,p1,184u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__96f6dba4(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__2e79bd5c(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__3671e7e7(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::VariantAst>>::push<compiler::front::parse::VariantAst> */
void tl_std_alloc_vec__push__52a942f8(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[17];
 tl_memcpy(v1,p1,136u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__895d99d9(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__b8e36956(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__ebfa45e7(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<i32>>::push<i32> */
void tl_std_alloc_vec__push__597fdae8(u8 *p0, i32 p1){
 u8 *v13=0,*v15=0;
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__2d90640f(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__1bb08a74(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__367cfe75(v13,p1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedCrate>>::push<compiler::driver::workspace::LoadedCrate> */
void tl_std_alloc_vec__push__5df73670(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[127];
 tl_memcpy(v1,p1,1016u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__2278e50d(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__2890d292(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__444dfd93(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<u8>>::push<u8> */
void tl_std_alloc_vec__push__69816026(u8 *p0, u8 p1){
 u8 *v13=0,*v15=0;
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__0c96aef9(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__13248446(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__8dd446b3(v13,p1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::FmtPiece>>::push<compiler::front::lex::FmtPiece> */
void tl_std_alloc_vec__push__7a955184(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[28];
 tl_memcpy(v1,p1,224u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__9005b86b(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__9d65e9ba(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__7e5e781f(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::WherePredAst>>::push<compiler::front::parse::WherePredAst> */
void tl_std_alloc_vec__push__84cc90ce(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[7];
 tl_memcpy(v1,p1,56u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__45b73e10(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__28eb8098(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__prim_store__2a6c3def(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::resolve::CrateId>>::push<compiler::front::resolve::CrateId> */
void tl_std_alloc_vec__push__86064fe8(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[1];
 tl_memcpy(v1,p1,4u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__2d90640f(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__1bb08a74(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__3d0b91cd(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::CalcStep>>::push<compiler::front::parse::CalcStep> */
void tl_std_alloc_vec__push__8aa17c08(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[21];
 tl_memcpy(v1,p1,168u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__1879d8f9(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__48c89354(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__0cda4113(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::FieldPatAst>>::push<compiler::front::parse::FieldPatAst> */
void tl_std_alloc_vec__push__8da6b338(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[14];
 tl_memcpy(v1,p1,112u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__0ab2e96d(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__02685ef0(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__18f65eb5(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::CostLineAst>>::push<compiler::front::lex::CostLineAst> */
void tl_std_alloc_vec__push__94615718(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[12];
 tl_memcpy(v1,p1,96u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__5100f539(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__15a54cac(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__5557ff8d(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::HandlerArm>>::push<compiler::front::parse::HandlerArm> */
void tl_std_alloc_vec__push__b61f2b1e(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[19];
 tl_memcpy(v1,p1,152u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__7f3d3522(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__30fdcc64(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__137258d3(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::EffectMember>>::push<compiler::front::parse::EffectMember> */
void tl_std_alloc_vec__push__b83ad858(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[62];
 tl_memcpy(v1,p1,496u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__3923dcc1(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__e89ff5ce(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__f991934b(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<usize>>::push<usize> */
void tl_std_alloc_vec__push__bccde0c0(u8 *p0, u64 p1){
 u8 *v13=0,*v15=0;
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__bcded0d5(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__05e12f38(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__224e0241(v13,p1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::EmittedFun>>::push<machine::a64::emit::EmittedFun> */
void tl_std_alloc_vec__push__c0e91250(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[36];
 tl_memcpy(v1,p1,288u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__a7c6675d(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__d5653472(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__88da9913(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedFile>>::push<compiler::driver::workspace::LoadedFile> */
void tl_std_alloc_vec__push__c9967bfa(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[31];
 tl_memcpy(v1,p1,248u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__e1692c24(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__5a8a5cc2(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__b5f7959d(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoExtraFile>>::push<compiler::driver::a64_mono::MonoExtraFile> */
void tl_std_alloc_vec__push__ca969e22(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[54];
 tl_memcpy(v1,p1,432u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__2e4693dc(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__5bc55b32(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__aa162c25(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::ClosureParamAst>>::push<compiler::front::parse::ClosureParamAst> */
void tl_std_alloc_vec__push__ccef0f16(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[11];
 tl_memcpy(v1,p1,88u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__2292c825(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__27bdc95a(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__0f061f9d(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CEmitFn>>::push<compiler::driver::c_lower::CEmitFn> */
void tl_std_alloc_vec__push__d525e6c8(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[25];
 tl_memcpy(v1,p1,200u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__d72d0651(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__b8844d5a(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__3698c83f(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TupleFieldAst>>::push<compiler::front::parse::TupleFieldAst> */
void tl_std_alloc_vec__push__f02329f6(u8 *p0, const u8 *p1){
 u8 *v13=0,*v15=0;
 u64 v1[18];
 tl_memcpy(v1,p1,144u);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,16UL)))==(tl_ld_u64(tl_ptr_add(p0,8UL)))?1u:0u)))==0u) goto L0;
 tl_std_alloc_vec__grow__fd8411a0(p0);
 goto L1;
L0:;
L1:;
 v13=tl_lang_ptr__add__0ea39022(tl_ld_ptr(p0),tl_ld_u64(tl_ptr_add(p0,16UL)));
 tl_lang_ptr__write__6a823f2d(v13,(u8*)v1);
 v15=tl_ptr_add(p0,16UL);
 tl_st_u64(v15,tl_add_u64(tl_ld_u64(v15),1UL));
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Stmt>>::reserve<compiler::front::parse::Stmt> */
void tl_std_alloc_vec__reserve__0246fa3f(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__3cf58a4a();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__7efc82a2(v54);
 tl_std_ptr__move_nonoverlapping__06b4278f(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__18435c74(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedFile>>::reserve<compiler::driver::workspace::LoadedFile> */
void tl_std_alloc_vec__reserve__04706ee9(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__c8350723();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__659393c4(v54);
 tl_std_ptr__move_nonoverlapping__30e63487(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__553c79c6(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<(usize, compiler::driver::c_lower::CVal)>>::reserve<(usize, compiler::driver::c_lower::CVal)> */
void tl_std_alloc_vec__reserve__068b0f21(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__29b50ddc();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__2b45cef2(v54);
 tl_std_ptr__move_nonoverlapping__0e789071(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__05730b92(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<std::alloc::arena::Id<compiler::front::parse::TypeAst>>>::reserve<std::alloc::arena::Id<compiler::front::parse::TypeAst>> */
void tl_std_alloc_vec__reserve__0865509f(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__align_of__06c5de0f();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__11ed0896(v54);
 tl_std_ptr__move_nonoverlapping__0d53cad9(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__14c78f50(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::VariantAst>>::reserve<compiler::front::parse::VariantAst> */
void tl_std_alloc_vec__reserve__10e88ed6(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__19ab57fe();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__eb82dcba(v54);
 tl_std_ptr__move_nonoverlapping__75ed1421(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__26fc2e14(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::ResultNameAst>>::reserve<compiler::front::parse::ResultNameAst> */
void tl_std_alloc_vec__reserve__128799d9(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__09b9068f();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__15580882(v54);
 tl_std_ptr__move_nonoverlapping__0eeb4bd1(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__1ef5658a(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlive>>::reserve<compiler::driver::a64_lower::PeepSlive> */
void tl_std_alloc_vec__reserve__1920897d(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__35f7c01b();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__16f6305c(v54);
 tl_std_ptr__move_nonoverlapping__152eefb7(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__244ec692(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::FmtHoleSeg>>::reserve<compiler::front::lex::FmtHoleSeg> */
void tl_std_alloc_vec__reserve__1c02cf91(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__45a5835f();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__00ae27aa(v54);
 tl_std_ptr__move_nonoverlapping__270a1f6f(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__d3ec4b0c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::DepSpec>>::reserve<compiler::driver::workspace::DepSpec> */
void tl_std_alloc_vec__reserve__1dcf2670(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__51871cef();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__1fa0ccb2(v54);
 tl_std_ptr__move_nonoverlapping__09a15bf7(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__19dbe91a(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::LoanSourceAst>>::reserve<compiler::front::parse::LoanSourceAst> */
void tl_std_alloc_vec__reserve__26628c8c(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__7aa47cb6();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__6ba8f05a(v54);
 tl_std_ptr__move_nonoverlapping__6dbef0a5(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__bbd093d4(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::GenericParamAst>>::reserve<compiler::front::parse::GenericParamAst> */
void tl_std_alloc_vec__reserve__28c33d0d(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__1973dd75();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__0be6d8c0(v54);
 tl_std_ptr__move_nonoverlapping__7cbffe57(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__17682286(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::GenericPathSeg>>::reserve<compiler::front::parse::GenericPathSeg> */
void tl_std_alloc_vec__reserve__28e821b2(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__6e260d37();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__003a28a2(v54);
 tl_std_ptr__move_nonoverlapping__20fc0339(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__4ceada78(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::CostLineAst>>::reserve<compiler::front::lex::CostLineAst> */
void tl_std_alloc_vec__reserve__293d0416(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__73a73430();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__098fbc66(v54);
 tl_std_ptr__move_nonoverlapping__17fca4dd(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__4e99e04c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<(std::alloc::string::String, usize, std::alloc::arena::Id<compiler::front::parse::Item>)>>::reserve<(std::alloc::string::String, usize, std::alloc::arena::Id<compiler::front::parse::Item>)> */
void tl_std_alloc_vec__reserve__31d4fe53(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__463fd2f5();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__096fa1b2(v54);
 tl_std_ptr__move_nonoverlapping__066de637(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__0381e0bc(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::CratePlanNode>>::reserve<compiler::driver::workspace::CratePlanNode> */
void tl_std_alloc_vec__reserve__32b19252(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__9f40b476();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__191abdc2(v54);
 tl_std_ptr__move_nonoverlapping__b819cd61(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__06c03904(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::HandlerArm>>::reserve<compiler::front::parse::HandlerArm> */
void tl_std_alloc_vec__reserve__3357a407(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__28e67c7d();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__58618792(v54);
 tl_std_ptr__move_nonoverlapping__dfbec8cf(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__693f0518(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFile>>::reserve<compiler::driver::a64_mono::MonoFile> */
void tl_std_alloc_vec__reserve__36ba8c31(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__87007907();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__7250693e(v54);
 tl_std_ptr__move_nonoverlapping__cd02de2f(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__d2de251c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CLoop>>::reserve<compiler::driver::c_lower::CLoop> */
void tl_std_alloc_vec__reserve__3b2693cb(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__6500d9a2();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__005bd25a(v54);
 tl_std_ptr__move_nonoverlapping__02d84857(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__16d1cf7c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::ImplMember>>::reserve<compiler::front::parse::ImplMember> */
void tl_std_alloc_vec__reserve__3bab5de5(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__0f643542();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__02629660(v54);
 tl_std_ptr__move_nonoverlapping__02d5f4c7(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__35caee0c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<bool>>::reserve<bool> */
void tl_std_alloc_vec__reserve__3bad0176(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__align_of__8b3f6b00();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__1a5c022a(v54);
 tl_std_ptr__move_nonoverlapping__7ec1ad31(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__197e0ce4(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::ClosureParamAst>>::reserve<compiler::front::parse::ClosureParamAst> */
void tl_std_alloc_vec__reserve__3ee88f15(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__64c047cf();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__65c6ab0a(v54);
 tl_std_ptr__move_nonoverlapping__4b4b55ff(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__4432a99e(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::FieldPatAst>>::reserve<compiler::front::parse::FieldPatAst> */
void tl_std_alloc_vec__reserve__3f13abda(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__1bbc1746();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__40c31a3a(v54);
 tl_std_ptr__move_nonoverlapping__1019e335(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__29efefb0(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LoweredVal>>::reserve<compiler::driver::a64_lower::LoweredVal> */
void tl_std_alloc_vec__reserve__43121957(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__1b5f49d5();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__3ac252b2(v54);
 tl_std_ptr__move_nonoverlapping__4a6203f7(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__9a38ba5a(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::ModuleExports>>::reserve<compiler::driver::workspace::ModuleExports> */
void tl_std_alloc_vec__reserve__438c9d0d(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__173a5193();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__0d4733a6(v54);
 tl_std_ptr__move_nonoverlapping__189c5b49(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__2ff8b3e6(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<usize>>::reserve<usize> */
void tl_std_alloc_vec__reserve__4a3f3d02(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__align_of__03908c0b();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__17233694(v54);
 tl_std_ptr__move_nonoverlapping__0faa85f5(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__4b22a012(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Pat>>::reserve<compiler::front::parse::Pat> */
void tl_std_alloc_vec__reserve__4ea44374(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__ca8049c6();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__8ee3043a(v54);
 tl_std_ptr__move_nonoverlapping__59fb99f5(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__0bf8563c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedCrate>>::reserve<compiler::driver::workspace::LoadedCrate> */
void tl_std_alloc_vec__reserve__545c80aa(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__d19ec326();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__7a7ce9fa(v54);
 tl_std_ptr__move_nonoverlapping__a7dff151(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__a86ce7cc(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::lex::FmtPiece>>::reserve<compiler::front::lex::FmtPiece> */
void tl_std_alloc_vec__reserve__5a50730c(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__6dabaafc();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__066625ce(v54);
 tl_std_ptr__move_nonoverlapping__fb3cc981(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__64c75cb4(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::PathSegKind>>::reserve<compiler::front::parse::PathSegKind> */
void tl_std_alloc_vec__reserve__61632475(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__35f7c01b();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__32b65474(v54);
 tl_std_ptr__move_nonoverlapping__152eefb7(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__706ce174(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::RawCallSite>>::reserve<compiler::driver::a64_lower::RawCallSite> */
void tl_std_alloc_vec__reserve__6174b995(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__09b9068f();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__0a8b8f06(v54);
 tl_std_ptr__move_nonoverlapping__0eeb4bd1(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__06601bec(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Clause>>::reserve<compiler::front::parse::Clause> */
void tl_std_alloc_vec__reserve__6e5bf634(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__dc101bb8();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__8afc908e(v54);
 tl_std_ptr__move_nonoverlapping__28d56bf1(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__52500cac(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TupleFieldAst>>::reserve<compiler::front::parse::TupleFieldAst> */
void tl_std_alloc_vec__reserve__72cf545d(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__a44b70ff();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__1440f8d4(v54);
 tl_std_ptr__move_nonoverlapping__dcd08657(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__b2cdd686(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFnInst>>::reserve<compiler::driver::a64_mono::MonoFnInst> */
void tl_std_alloc_vec__reserve__73ab1db7(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__fa067e8d();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__3929729a(v54);
 tl_std_ptr__move_nonoverlapping__c771a227(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__0d90b790(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<lang::option::Option<u32>>>::reserve<lang::option::Option<u32>> */
void tl_std_alloc_vec__reserve__7d6fe558(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__align_of__03908c0b();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__b409b17e(v54);
 tl_std_ptr__move_nonoverlapping__0faa85f5(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__019def26(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::CalcStep>>::reserve<compiler::front::parse::CalcStep> */
void tl_std_alloc_vec__reserve__89ffd59a(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__6cfe6397();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__e957dd86(v54);
 tl_std_ptr__move_nonoverlapping__66dc5857(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__370b03cc(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::EmittedFun>>::reserve<machine::a64::emit::EmittedFun> */
void tl_std_alloc_vec__reserve__9736e3ca(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__bac535b6();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__fd3dbc5a(v54);
 tl_std_ptr__move_nonoverlapping__1b0198b1(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__6a351f0c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlot>>::reserve<compiler::driver::a64_lower::PeepSlot> */
void tl_std_alloc_vec__reserve__a0dc6f30(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__29b50ddc();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__2b78bf2a(v54);
 tl_std_ptr__move_nonoverlapping__0e789071(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__2df4a980(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CEmitFn>>::reserve<compiler::driver::c_lower::CEmitFn> */
void tl_std_alloc_vec__reserve__a4d068fa(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__73e0a166();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__8272db3a(v54);
 tl_std_ptr__move_nonoverlapping__6c2f865d(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__7fac4738(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::MatchArm>>::reserve<compiler::front::parse::MatchArm> */
void tl_std_alloc_vec__reserve__d87dc018(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__19724b06();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__501c12d6(v54);
 tl_std_ptr__move_nonoverlapping__0627b359(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__3210348c(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::EffectMember>>::reserve<compiler::front::parse::EffectMember> */
void tl_std_alloc_vec__reserve__e0ca52c2(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__8cabc272();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__bb090c82(v54);
 tl_std_ptr__move_nonoverlapping__bba474cd(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__34fe32d8(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::FlatUseEntry>>::reserve<compiler::driver::workspace::FlatUseEntry> */
void tl_std_alloc_vec__reserve__f0b67a4a(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__7e23e3a5();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__06c3778a(v54);
 tl_std_ptr__move_nonoverlapping__5bedbb91(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__3d827488(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoExtraFile>>::reserve<compiler::driver::a64_mono::MonoExtraFile> */
void tl_std_alloc_vec__reserve__f2045279(u8 *p0, u64 p1){
 u8 v22=0,v42=0;
 u64 v6=0,v11=0,v13=0,v14=0,v26=0,v29=0,v30=0,v35=0,v40=0,v48=0,v49=0,v54=0,v66=0;
 u8 *v56=0,*v63=0;
 v6=tl_sub_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),tl_ld_u64(tl_ptr_add(p0,16UL)));
 if((((u8)((p1)<=(v6)?1u:0u)))==0u) goto L0;
 return;
L0:;
 v11=tl_std_alloc_alloc__checked_cap_add(tl_ld_u64(tl_ptr_add(p0,16UL)),p1);
 v13=tl_std_mem__size_of__76562c13();
 v14=tl_lang_int__cast_unsigned__6c098a96(tl_u64_to_i64(9223372036854775807UL));
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))==(0UL)?1u:0u)))==0u) goto L2;
 if((((u8)((v11)<(4UL)?1u:0u)))==0u) goto L4;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L6;
 v26=tl_div_u64(v14,v13);
 v22=((u8)((4UL)<=(v26)?1u:0u));
 goto L7;
L6:;
 v22=(u8)1u;
L7:;
 if((v22)==0u) goto L4;
 v29=4UL;
 goto L5;
L4:;
 v29=v11;
L5:;
 v30=v29;
 goto L3;
L2:;
 v35=tl_div_u64(18446744073709551615UL,2UL);
 if((((u8)((tl_ld_u64(tl_ptr_add(p0,8UL)))<=(v35)?1u:0u)))==0u) goto L8;
 v40=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 if((((u8)((v40)>=(v11)?1u:0u)))==0u) goto L8;
 if((((u8)((v13)==(0UL)?1u:0u)))!=0u) goto L10;
 v48=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 v49=tl_div_u64(v14,v13);
 v42=((u8)((v48)<=(v49)?1u:0u));
 goto L11;
L10:;
 v42=(u8)1u;
L11:;
 if((v42)==0u) goto L8;
 v30=tl_mul_u64(tl_ld_u64(tl_ptr_add(p0,8UL)),2UL);
 goto L9;
L8:;
 v30=v11;
L9:;
L3:;
 v54=v30;
 tl_std_alloc_alloc__check_array_size(v54,v13);
 v56=tl_std_alloc_alloc__alloc_array__81993094(v54);
 tl_std_ptr__move_nonoverlapping__21bc39bf(tl_ld_ptr(p0),v56,tl_ld_u64(tl_ptr_add(p0,16UL)));
 v63=tl_ld_ptr(p0);
 v66=tl_ld_u64(tl_ptr_add(p0,8UL));
 tl_st_ptr(p0,v56);
 tl_st_u64(tl_ptr_add(p0,8UL),v54);
 tl_std_alloc_alloc__dealloc_array__87215036(v63,v66);
 return;
}
/* <std::alloc::vec::Vec<(std::alloc::string::String, bool)>>::swap<(std::alloc::string::String, bool)> */
void tl_std_alloc_vec__swap__f31d6062(u8 *p0, u64 p1, u64 p2){
 u64 v6[4],v7[4],v10[4],v11[4];
 if((((u8)((p1)!=(p2)?1u:0u)))==0u) goto L0;
 tl_std_ptr__take_at__dd7e660f((u8*)v6,tl_ld_ptr(p0),p1);
 tl_memmove((u8*)v7,(u8*)v6,32u);
 tl_std_ptr__replace_at__ed870699((u8*)v10,tl_ld_ptr(p0),p2,(u8*)v7);
 tl_memmove((u8*)v11,(u8*)v10,32u);
 tl_std_ptr__write_at__7d4c77f0(tl_ld_ptr(p0),p1,(u8*)v11);
 goto L1;
L0:;
L1:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoLayout>>::update<(u64, u64), (), compiler::driver::a64_mono::MonoLayout> */
void tl_std_alloc_vec__update__033dfa8b(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__115c4f88(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<std::alloc::string::String>>::update<(u64, u64), (), std::alloc::string::String> */
void tl_std_alloc_vec__update__035efeb6(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__28871510(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<bool>>::update<(u64, u64), (), bool> */
void tl_std_alloc_vec__update__17600f7c(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__13248446(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Clause>>::update<(u64, u64), (), compiler::front::parse::Clause> */
void tl_std_alloc_vec__update__21f3beda(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__1bb39326(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CLoop>>::update<(u64, u64), (), compiler::driver::c_lower::CLoop> */
void tl_std_alloc_vec__update__285a3975(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__48ecb63e(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::GenericPathSeg>>::update<(u64, u64), (), compiler::front::parse::GenericPathSeg> */
void tl_std_alloc_vec__update__2d26b240(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__06671c82(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<usize>>::update<(u64, u64), (), usize> */
void tl_std_alloc_vec__update__339dfbf8(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__05e12f38(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<i32>>::update<(u64, u64), (), i32> */
void tl_std_alloc_vec__update__4f17977c(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__1bb08a74(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CEmitFn>>::update<(u64, u64), (), compiler::driver::c_lower::CEmitFn> */
void tl_std_alloc_vec__update__5f67b794(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__b8844d5a(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFieldLayout>>::update<(u64, u64), (), compiler::driver::a64_mono::MonoFieldLayout> */
void tl_std_alloc_vec__update__67d0f74d(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__4e61f97e(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CVal>>::update<(u64, u64), (), compiler::driver::c_lower::CVal> */
void tl_std_alloc_vec__update__6b69a994(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__00138e4c(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::FailFrameEntry>>::update<(u64, u64), (), compiler::driver::a64_lower::FailFrameEntry> */
void tl_std_alloc_vec__update__729fc68d(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__12cff264(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::RelocRequest>>::update<(u64, u64), (), machine::a64::emit::RelocRequest> */
void tl_std_alloc_vec__update__9d55fcc3(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__0c74ea98(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LoweredVal>>::update<(u64, u64), (), compiler::driver::a64_lower::LoweredVal> */
void tl_std_alloc_vec__update__dab4781d(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__6f1c913a(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LoopEntry>>::update<(u64, u64), (), compiler::driver::a64_lower::LoopEntry> */
void tl_std_alloc_vec__update__e888e258(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__02685ef0(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFile>>::update<(u64, u64), (), compiler::driver::a64_mono::MonoFile> */
void tl_std_alloc_vec__update__f3a91a87(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__2e79bd5c(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<compiler::obj::elf::ObjSymbol>>::update<(u64, u64), (), compiler::obj::elf::ObjSymbol> */
void tl_std_alloc_vec__update__fbc0822a(u8 *p0, u64 p1, const u8 *p2){
 u8 *v5=0;
 u64 v2[2];
 tl_memcpy(v2,p2,16u);
 v5=tl_lang_ptr__add__1e1e1992(tl_ld_ptr(p0),p1);
 if(tl_a64_fail_is_active()) goto L0;
 tl_lang_ptr__with_mut__035aea0a(v5,(u8*)v2);
 if(tl_a64_fail_is_active()) goto L0;
 return;
L0:;
 return;
}
/* <std::alloc::vec::Vec<u8>>::update_slice<(u64, u64), isize, u8> */
i64 tl_std_alloc_vec__update_slice__1fbabe96(u8 *p0, const u8 *p1){
 u64 v4=0;
 i64 v7=0;
 u64 v1[2];
 tl_memcpy(v1,p1,16u);
 v4=tl_ld_u64(tl_ptr_add(p0,16UL));
 v7=tl_std_alloc_vec__with_mut_slice_raw__7430c432(tl_ld_ptr(p0),v4,(u8*)v1);
 if(tl_a64_fail_is_active()) goto L0;
 return v7;
L0:;
 return 0;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFieldLayout>>::with_capacity<compiler::driver::a64_mono::MonoFieldLayout> */
void tl_std_alloc_vec__with_capacity__01c5045f(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__51871cef();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__1fa0ccb2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoTy>>::with_capacity<compiler::driver::a64_mono::MonoTy> */
void tl_std_alloc_vec__with_capacity__01d68fda(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__6500d9a2();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__005bd25a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<u8>>::with_capacity<u8> */
void tl_std_alloc_vec__with_capacity__08689df3(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__align_of__8b3f6b00();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__1a5c022a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<usize>>::with_capacity<usize> */
void tl_std_alloc_vec__with_capacity__0ef92958(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__align_of__03908c0b();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__17233694(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CDecl>>::with_capacity<compiler::driver::c_lower::CDecl> */
void tl_std_alloc_vec__with_capacity__19da1255(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__35f7c01b();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__32b65474(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFnInst>>::with_capacity<compiler::driver::a64_mono::MonoFnInst> */
void tl_std_alloc_vec__with_capacity__23030103(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__fa067e8d();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__3929729a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::obj::elf::ObjSymbol>>::with_capacity<compiler::obj::elf::ObjSymbol> */
void tl_std_alloc_vec__with_capacity__299e689e(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__19724b06();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__501c12d6(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::EmittedFun>>::with_capacity<machine::a64::emit::EmittedFun> */
void tl_std_alloc_vec__with_capacity__2abe86f4(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__bac535b6();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__fd3dbc5a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::LoweredVal>>::with_capacity<compiler::driver::a64_lower::LoweredVal> */
void tl_std_alloc_vec__with_capacity__2d154f73(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__1b5f49d5();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__3ac252b2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Block>>::with_capacity<compiler::front::parse::Block> */
void tl_std_alloc_vec__with_capacity__32f9df12(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__7aa47cb6();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__6ba8f05a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<u32>>::with_capacity<u32> */
void tl_std_alloc_vec__with_capacity__3457ff70(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__align_of__06c5de0f();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__11ed0896(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::passes::plugin_wire::CallSiteFrameInfo>>::with_capacity<compiler::passes::plugin_wire::CallSiteFrameInfo> */
void tl_std_alloc_vec__with_capacity__345b70fd(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__6e260d37();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__003a28a2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<std::alloc::vec::Vec<u8>>>::with_capacity<std::alloc::vec::Vec<u8>> */
void tl_std_alloc_vec__with_capacity__4db53b65(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__29b50ddc();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__2b45cef2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoLayout>>::with_capacity<compiler::driver::a64_mono::MonoLayout> */
void tl_std_alloc_vec__with_capacity__5074e4c9(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__173a5193();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__0d4733a6(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlot>>::with_capacity<compiler::driver::a64_lower::PeepSlot> */
void tl_std_alloc_vec__with_capacity__597fbe62(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__29b50ddc();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__2b78bf2a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<machine::a64::emit::RelocRequest>>::with_capacity<machine::a64::emit::RelocRequest> */
void tl_std_alloc_vec__with_capacity__5aa38c25(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__09b9068f();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__0a8b8f06(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<(u32, bool)>>::with_capacity<(u32, bool)> */
void tl_std_alloc_vec__with_capacity__5fdfa3b3(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__align_of__03908c0b();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__b409b17e(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::c_lower::CEmitFn>>::with_capacity<compiler::driver::c_lower::CEmitFn> */
void tl_std_alloc_vec__with_capacity__61daeb2c(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__73e0a166();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__8272db3a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_lower::PeepSlive>>::with_capacity<compiler::driver::a64_lower::PeepSlive> */
void tl_std_alloc_vec__with_capacity__6fc0efd9(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__35f7c01b();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__16f6305c(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::TypeAst>>::with_capacity<compiler::front::parse::TypeAst> */
void tl_std_alloc_vec__with_capacity__76db62ff(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__1973dd75();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__0be6d8c0(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::CratePlanNode>>::with_capacity<compiler::driver::workspace::CratePlanNode> */
void tl_std_alloc_vec__with_capacity__8510fbc4(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__9f40b476();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__191abdc2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Item>>::with_capacity<compiler::front::parse::Item> */
void tl_std_alloc_vec__with_capacity__93f14b58(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__0f643542();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__02629660(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<(std::alloc::string::String, compiler::driver::c_lower::CVal)>>::with_capacity<(std::alloc::string::String, compiler::driver::c_lower::CVal)> */
void tl_std_alloc_vec__with_capacity__968eede1(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__463fd2f5();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__096fa1b2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Pat>>::with_capacity<compiler::front::parse::Pat> */
void tl_std_alloc_vec__with_capacity__c02beeae(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__ca8049c6();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__8ee3043a(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::AttrAst>>::with_capacity<compiler::front::parse::AttrAst> */
void tl_std_alloc_vec__with_capacity__c4a24a32(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__73a73430();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__098fbc66(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Clause>>::with_capacity<compiler::front::parse::Clause> */
void tl_std_alloc_vec__with_capacity__cb3a6db6(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__dc101bb8();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__8afc908e(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::front::parse::Expr>>::with_capacity<compiler::front::parse::Expr> */
void tl_std_alloc_vec__with_capacity__cc061fec(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__3cf58a4a();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__7efc82a2(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::workspace::LoadedCrate>>::with_capacity<compiler::driver::workspace::LoadedCrate> */
void tl_std_alloc_vec__with_capacity__cd81e3c4(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__d19ec326();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__7a7ce9fa(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* <std::alloc::vec::Vec<compiler::driver::a64_mono::MonoFile>>::with_capacity<compiler::driver::a64_mono::MonoFile> */
void tl_std_alloc_vec__with_capacity__f2114935(u8 *__ret, u64 p0){
 u64 v2=0;
 u8 *v4=0;
 u64 v5[3];
 v2=tl_std_mem__size_of__87007907();
 tl_std_alloc_alloc__check_array_size(p0,v2);
 v4=tl_std_alloc_alloc__alloc_array__7250693e(p0);
 memset((u8*)v5,0,24u);
 tl_st_ptr((u8*)v5,v4);
 tl_st_u64(tl_ptr_add((u8*)v5,8UL),p0);
 tl_st_u64(tl_ptr_add((u8*)v5,16UL),0UL);
 tl_memcpy(__ret,(u8*)v5,24u);
 return;
}
/* std::alloc::vec::with_mut_slice_raw<(u64, u64), isize, u8> */
i64 tl_std_alloc_vec__with_mut_slice_raw__7430c432(u8 *p0, u64 p1, const u8 *p2){
 u64 _sl[2];
 tl_st_ptr((u8 *)_sl, p0); tl_st_u64((u8 *)_sl + 8, p1);
 return ((i64 (*)(u8 *, const u8 *))tl_ld_fn(p2))(tl_ld_ptr(p2 + 8), (const u8 *)_sl);
}
