/* module: std::hash */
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
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static u64 tl_or_u64(u64 a,u64 b){return a|b;}
static u64 tl_xor_u64(u64 a,u64 b){return a^b;}
static u64 tl_wadd_u64(u64 a,u64 b){return a+b;}
static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}
extern u64 tl_lang_int__copy__2010e18a(u8 *p0);
extern u64 tl_lang_int__wrapping_mul__197084a3(u64 p0, u64 p1);
extern u64 tl_lang_int__wrapping_shl__c0a4e181(u64 p0, u32 p1);
extern u64 tl_lang_int__wrapping_shr__e3ed48a7(u64 p0, u32 p1);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
extern void tl_lang_str__as_bytes__21a51809(u8 *__ret, const u8 *p0);
extern void tl_std_alloc_string__hash__16fb3418(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_hash__hash__5ae79358(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_hash__hash__fa658e50(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_hash__hash__fecb4500(u8 *__ret, const u8 *p0, const u8 *p1);
u64 tl_std_hash__hash_one__ade37fdb(u8 *p0);
u64 tl_std_hash__hash_one__c495e79d(u8 *p0);
u64 tl_std_hash__hash_one__d21c4edd(u8 *p0);
u64 tl_std_hash__mix_word__8ec5d438(u64 p0, u64 p1);
void tl_std_hash__new__cd6b9216(u8 *__ret);
void tl_std_hash__write__be92fd67(u8 *__ret, const u8 *p0, const u8 *p1);
void tl_std_hash__write_u32__65cc5be1(u8 *__ret, const u8 *p0, u32 p1);
void tl_std_hash__write_u64__7800886f(u8 *__ret, const u8 *p0, u64 p1);
void tl_std_hash__write_u8__6d701cc9(u8 *__ret, const u8 *p0, u8 p1);
void tl_std_hash__write_usize__13806b69(u8 *__ret, const u8 *p0, u64 p1);

/* <u64 as Hash>::hash<std::hash::FxHasher> */
void tl_std_hash__hash__5ae79358(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v1[1],v3[1];
 tl_memcpy(v1,p1,8u);
 tl_std_hash__write_u64__7800886f((u8*)v3,(u8*)v1,tl_ld_u64(p0));
 tl_memcpy(__ret,(u8*)v3,8u);
 return;
}
/* <u32 as Hash>::hash<std::hash::FxHasher> */
void tl_std_hash__hash__fa658e50(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v1[1],v3[1];
 tl_memcpy(v1,p1,8u);
 tl_std_hash__write_u32__65cc5be1((u8*)v3,(u8*)v1,tl_ld_u32(p0));
 tl_memcpy(__ret,(u8*)v3,8u);
 return;
}
/* <str as Hash>::hash<std::hash::FxHasher> */
void tl_std_hash__hash__fecb4500(u8 *__ret, const u8 *p0, const u8 *p1){
 u64 v2=0;
 u64 v0[2],v1[1],v3[1],v4[1],v5[2],v6[1],v7[1],v9[1];
 tl_memcpy(v0,p0,16u);
 tl_memcpy(v1,p1,8u);
 tl_memmove((u8*)v3,(u8*)v1,8u);
 v2=tl_lang_slice__len__1de54fcb((u8*)v0);
 tl_std_hash__write_usize__13806b69((u8*)v4,(u8*)v3,v2);
 tl_memmove((u8*)v6,(u8*)v4,8u);
 tl_lang_str__as_bytes__21a51809((u8*)v5,(u8*)v0);
 tl_std_hash__write__be92fd67((u8*)v7,(u8*)v6,(u8*)v5);
 tl_std_hash__write_u8__6d701cc9((u8*)v9,(u8*)v7,((u8)255u));
 tl_memcpy(__ret,(u8*)v9,8u);
 return;
}
/* std::hash::hash_one<u64> */
u64 tl_std_hash__hash_one__ade37fdb(u8 *p0){
 u64 v1[1],v4[1];
 tl_std_hash__new__cd6b9216((u8*)v1);
 tl_std_hash__hash__5ae79358((u8*)v4,p0,(u8*)v1);
 return tl_lang_int__copy__2010e18a((u8*)v4);
}
/* std::hash::hash_one<u32> */
u64 tl_std_hash__hash_one__c495e79d(u8 *p0){
 u64 v1[1],v4[1];
 tl_std_hash__new__cd6b9216((u8*)v1);
 tl_std_hash__hash__fa658e50((u8*)v4,p0,(u8*)v1);
 return tl_lang_int__copy__2010e18a((u8*)v4);
}
/* std::hash::hash_one<std::alloc::string::String> */
u64 tl_std_hash__hash_one__d21c4edd(u8 *p0){
 u64 v1[1],v4[1];
 tl_std_hash__new__cd6b9216((u8*)v1);
 tl_std_alloc_string__hash__16fb3418((u8*)v4,p0,(u8*)v1);
 return tl_lang_int__copy__2010e18a((u8*)v4);
}
/* <std::hash::FxHasher>::mix_word */
u64 tl_std_hash__mix_word__8ec5d438(u64 p0, u64 p1){
 u64 v4=0,v6=0;
 v4=tl_lang_int__wrapping_shl__c0a4e181(p0,5u);
 v6=tl_lang_int__wrapping_shr__e3ed48a7(p0,59u);
 return tl_lang_int__wrapping_mul__197084a3(tl_xor_u64(tl_or_u64(v4,v6),p1),5871781006564002453UL);
}
/* <std::hash::FxHasher>::new */
void tl_std_hash__new__cd6b9216(u8 *__ret){
 u64 v0[1];
 memset((u8*)v0,0,8u);
 tl_st_u64((u8*)v0,0UL);
 tl_memcpy(__ret,(u8*)v0,8u);
 return;
}
/* <std::hash::FxHasher as Hasher>::write */
void tl_std_hash__write__be92fd67(u8 *__ret, const u8 *p0, const u8 *p1){
 u64 v2=0,v5=0,v7=0,v8=0,v11=0;
 u8 *v9=0;
 u64 v0[1],v1[2],v13[1];
 tl_memcpy(v0,p0,8u);
 tl_memcpy(v1,p1,16u);
 v2=tl_ld_u64((u8*)v0);
 v5=0UL;
 v7=tl_lang_slice__len__1de54fcb((u8*)v1);
L0:;
 if((v5)>=(v7)) goto L2;
 v8=v5;
 v9=tl_ld_ptr((u8*)v1);
 tl_bounds((u64)(v8),tl_ld_u64((u8*)v1+8));
 v11=((u64)(tl_ld_u8(tl_ptr_add(v9,(u64)(v8)*1UL))));
 v2=tl_std_hash__mix_word__8ec5d438(v2,v11);
 v5=tl_wadd_u64(v5,1UL);
 goto L0;
L2:;
 memset((u8*)v13,0,8u);
 tl_st_u64((u8*)v13,v2);
 tl_memcpy(__ret,(u8*)v13,8u);
 return;
}
/* <std::hash::FxHasher as Hasher>::write_u32 */
void tl_std_hash__write_u32__65cc5be1(u8 *__ret, const u8 *p0, u32 p1){
 u64 v0[1],v2[1];
 tl_memcpy(v0,p0,8u);
 memset((u8*)v2,0,8u);
 tl_st_u64((u8*)v2,tl_std_hash__mix_word__8ec5d438(tl_ld_u64((u8*)v0),((u64)(p1))));
 tl_memcpy(__ret,(u8*)v2,8u);
 return;
}
/* <std::hash::FxHasher as Hasher>::write_u64 */
void tl_std_hash__write_u64__7800886f(u8 *__ret, const u8 *p0, u64 p1){
 u64 v0[1],v2[1];
 tl_memcpy(v0,p0,8u);
 memset((u8*)v2,0,8u);
 tl_st_u64((u8*)v2,tl_std_hash__mix_word__8ec5d438(tl_ld_u64((u8*)v0),p1));
 tl_memcpy(__ret,(u8*)v2,8u);
 return;
}
/* <std::hash::FxHasher as Hasher>::write_u8 */
void tl_std_hash__write_u8__6d701cc9(u8 *__ret, const u8 *p0, u8 p1){
 u64 v0[1],v2[1];
 tl_memcpy(v0,p0,8u);
 memset((u8*)v2,0,8u);
 tl_st_u64((u8*)v2,tl_std_hash__mix_word__8ec5d438(tl_ld_u64((u8*)v0),((u64)(p1))));
 tl_memcpy(__ret,(u8*)v2,8u);
 return;
}
/* <std::hash::FxHasher as Hasher>::write_usize */
void tl_std_hash__write_usize__13806b69(u8 *__ret, const u8 *p0, u64 p1){
 u64 v0[1],v2[1];
 tl_memcpy(v0,p0,8u);
 memset((u8*)v2,0,8u);
 tl_st_u64((u8*)v2,tl_std_hash__mix_word__8ec5d438(tl_ld_u64((u8*)v0),((u64)(p1))));
 tl_memcpy(__ret,(u8*)v2,8u);
 return;
}
