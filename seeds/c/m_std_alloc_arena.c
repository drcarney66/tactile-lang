/* module: std::alloc::arena */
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
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static u32 tl_add_u32(u32 a,u32 b){u32 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}
extern void tl_compiler_front_lex__from_raw__d0c610a1(u8 *__ret, u32 p0);
extern u32 tl_lang_int__narrow__01afc019(u64 p0);
extern u64 tl_std_alloc_hashmap__len__ed86fca8(u8 *p0);
extern void tl_std_alloc_vec__get__172b88e9(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__1a37f335(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__21d8c3e1(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__535b1325(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__5aba6ed9(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__73aa0f91(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__ce5a0725(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__get__d420d4f9(u8 *__ret, u8 *p0, u64 p1);
extern void tl_std_alloc_vec__push__07253f7c(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__0a612a38(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__129e3fda(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__321c57e4(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__3233183e(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__3558ac2c(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__3d4570e4(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__4176e1c2(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__94615718(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__push__b61f2b1e(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__with_capacity__299e689e(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__32f9df12(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__76db62ff(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__93f14b58(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__c02beeae(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__c4a24a32(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__cb3a6db6(u8 *__ret, u64 p0);
extern void tl_std_alloc_vec__with_capacity__cc061fec(u8 *__ret, u64 p0);
void tl_std_alloc_arena__alloc__017809e6(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__09a924cd(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__1bac1dc7(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__2688174f(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__74792445(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__a0742ac9(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__a745f5f9(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__b6e8a036(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__b8f743ad(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__alloc__da0c5117(u8 *__ret, u8 *p0, const u8 *p1);
u64 tl_std_alloc_arena__as_usize__03f0529e(const u8 *p0);
void tl_std_alloc_arena__at__43e817b1(u8 *__ret, const u8 *p0, u32 p1);
void tl_std_alloc_arena__empty__024a16a4(u8 *__ret);
void tl_std_alloc_arena__get__292f8bd2(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__346a1511(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__5d78ebe2(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__78d350d0(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__9f3380b6(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__d8efd0ae(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__deae146d(u8 *__ret, u8 *p0, const u8 *p1);
void tl_std_alloc_arena__get__e3dd3d72(u8 *__ret, u8 *p0, const u8 *p1);
u8 * tl_std_alloc_arena__index__10d5c268(u8 *p0, const u8 *p1);
u8 * tl_std_alloc_arena__index__61eea520(u8 *p0, const u8 *p1);
u8 * tl_std_alloc_arena__index__773653ac(u8 *p0, const u8 *p1);
u32 tl_std_alloc_arena__index__9834287c(const u8 *p0);
u8 * tl_std_alloc_arena__index__ce7b77bf(u8 *p0, const u8 *p1);
u32 tl_std_alloc_arena__len__10a68287(const u8 *p0);
void tl_std_alloc_arena__new__2fa31200(u8 *__ret, u32 p0, u32 p1);
u32 tl_std_alloc_arena__start__230c4ad0(const u8 *p0);
void tl_std_alloc_arena__with_capacity__53db5d3f(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__71bd2cc7(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__a1d61a9d(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__ac88ee81(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__b0f74e08(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__d16cbfc5(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__d3e319ad(u8 *__ret, u64 p0);
void tl_std_alloc_arena__with_capacity__f3177729(u8 *__ret, u64 p0);

/* <std::alloc::arena::Arena<compiler::front::parse::TypeAst>>::alloc<compiler::front::parse::TypeAst> */
void tl_std_alloc_arena__alloc__017809e6(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[15],v11[1];
 tl_memcpy(v1,p1,120u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__3233183e(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Block>>::alloc<compiler::front::parse::Block> */
void tl_std_alloc_arena__alloc__09a924cd(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[4],v11[1];
 tl_memcpy(v1,p1,28u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__321c57e4(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::IndArm>>::alloc<compiler::front::parse::IndArm> */
void tl_std_alloc_arena__alloc__1bac1dc7(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[9],v11[1];
 tl_memcpy(v1,p1,72u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__07253f7c(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Clause>>::alloc<compiler::front::parse::Clause> */
void tl_std_alloc_arena__alloc__2688174f(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[20],v11[1];
 tl_memcpy(v1,p1,160u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__3558ac2c(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Expr>>::alloc<compiler::front::parse::Expr> */
void tl_std_alloc_arena__alloc__74792445(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[22],v11[1];
 tl_memcpy(v1,p1,176u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__0a612a38(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::AttrAst>>::alloc<compiler::front::parse::AttrAst> */
void tl_std_alloc_arena__alloc__a0742ac9(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[12],v11[1];
 tl_memcpy(v1,p1,96u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__94615718(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Item>>::alloc<compiler::front::parse::Item> */
void tl_std_alloc_arena__alloc__a745f5f9(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[69],v11[1];
 tl_memcpy(v1,p1,552u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__4176e1c2(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::HandlerArm>>::alloc<compiler::front::parse::HandlerArm> */
void tl_std_alloc_arena__alloc__b6e8a036(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[19],v11[1];
 tl_memcpy(v1,p1,152u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__b61f2b1e(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Pat>>::alloc<compiler::front::parse::Pat> */
void tl_std_alloc_arena__alloc__b8f743ad(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[32],v11[1];
 tl_memcpy(v1,p1,256u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__3d4570e4(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::MatchArm>>::alloc<compiler::front::parse::MatchArm> */
void tl_std_alloc_arena__alloc__da0c5117(u8 *__ret, u8 *p0, const u8 *p1){
 u32 v7=0;
 u64 v5=0;
 u64 v1[13],v11[1];
 tl_memcpy(v1,p1,104u);
 v5=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v7=tl_lang_int__narrow__01afc019(v5);
 tl_std_alloc_vec__push__129e3fda(p0,(u8*)v1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v11,v7);
 tl_memcpy(__ret,(u8*)v11,4u);
 return;
}
/* <std::alloc::arena::Id<compiler::front::parse::HandlerArm>>::as_usize<compiler::front::parse::HandlerArm> */
u64 tl_std_alloc_arena__as_usize__03f0529e(const u8 *p0){
 u64 v0[1];
 tl_memcpy(v0,p0,4u);
 return ((u64)(tl_ld_u32((u8*)v0)));
}
/* <std::alloc::arena::IdRange<compiler::front::parse::MatchArm>>::at<compiler::front::parse::MatchArm> */
void tl_std_alloc_arena__at__43e817b1(u8 *__ret, const u8 *p0, u32 p1){
 u32 v3=0;
 u64 v0[1],v4[1];
 tl_memcpy(v0,p0,8u);
 v3=tl_add_u32(tl_ld_u32((u8*)v0),p1);
 tl_compiler_front_lex__from_raw__d0c610a1((u8*)v4,v3);
 tl_memcpy(__ret,(u8*)v4,4u);
 return;
}
/* <std::alloc::arena::IdRange<compiler::front::parse::HandlerArm>>::empty<compiler::front::parse::HandlerArm> */
void tl_std_alloc_arena__empty__024a16a4(u8 *__ret){
 u64 v0[1];
 memset((u8*)v0,0,8u);
 tl_st_u32((u8*)v0,0u);
 tl_st_u32(tl_ptr_add((u8*)v0,4UL),0u);
 tl_memcpy(__ret,(u8*)v0,8u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Expr>>::get<compiler::front::parse::Expr> */
void tl_std_alloc_arena__get__292f8bd2(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__5aba6ed9((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::HandlerArm>>::get<compiler::front::parse::HandlerArm> */
void tl_std_alloc_arena__get__346a1511(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__21d8c3e1((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Item>>::get<compiler::front::parse::Item> */
void tl_std_alloc_arena__get__5d78ebe2(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__1a37f335((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::MatchArm>>::get<compiler::front::parse::MatchArm> */
void tl_std_alloc_arena__get__78d350d0(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__ce5a0725((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Pat>>::get<compiler::front::parse::Pat> */
void tl_std_alloc_arena__get__9f3380b6(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__d420d4f9((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Block>>::get<compiler::front::parse::Block> */
void tl_std_alloc_arena__get__d8efd0ae(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__73aa0f91((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::TypeAst>>::get<compiler::front::parse::TypeAst> */
void tl_std_alloc_arena__get__deae146d(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__535b1325((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::AttrAst>>::get<compiler::front::parse::AttrAst> */
void tl_std_alloc_arena__get__e3dd3d72(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v4=0;
 u64 v1[1],v6[2];
 tl_memcpy(v1,p1,4u);
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 tl_std_alloc_vec__get__172b88e9((u8*)v6,p0,v4);
 tl_memcpy(__ret,(u8*)v6,16u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Block> as Index>::index<compiler::front::parse::Block> */
u8 * tl_std_alloc_arena__index__10d5c268(u8 *p0, const u8 *p1){
 u64 v4=0;
 u8 *v3=0,*v5=0;
 u64 v1[1];
 tl_memcpy(v1,p1,4u);
 v3=p0;
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 v5=tl_ld_ptr(tl_ptr_add(v3,0UL));
 tl_bounds((u64)(v4),tl_ld_u64(tl_ptr_add(v3,16UL)));
 return tl_ptr_add(v5,(u64)(v4)*28UL);
}
/* <std::alloc::arena::Arena<compiler::front::parse::Pat> as Index>::index<compiler::front::parse::Pat> */
u8 * tl_std_alloc_arena__index__61eea520(u8 *p0, const u8 *p1){
 u64 v4=0;
 u8 *v3=0,*v5=0;
 u64 v1[1];
 tl_memcpy(v1,p1,4u);
 v3=p0;
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 v5=tl_ld_ptr(tl_ptr_add(v3,0UL));
 tl_bounds((u64)(v4),tl_ld_u64(tl_ptr_add(v3,16UL)));
 return tl_ptr_add(v5,(u64)(v4)*256UL);
}
/* <std::alloc::arena::Arena<compiler::front::parse::Expr> as Index>::index<compiler::front::parse::Expr> */
u8 * tl_std_alloc_arena__index__773653ac(u8 *p0, const u8 *p1){
 u64 v4=0;
 u8 *v3=0,*v5=0;
 u64 v1[1];
 tl_memcpy(v1,p1,4u);
 v3=p0;
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 v5=tl_ld_ptr(tl_ptr_add(v3,0UL));
 tl_bounds((u64)(v4),tl_ld_u64(tl_ptr_add(v3,16UL)));
 return tl_ptr_add(v5,(u64)(v4)*176UL);
}
/* <std::alloc::arena::Id<compiler::front::parse::Item>>::index<compiler::front::parse::Item> */
u32 tl_std_alloc_arena__index__9834287c(const u8 *p0){
 u64 v0[1];
 tl_memcpy(v0,p0,4u);
 return tl_ld_u32((u8*)v0);
}
/* <std::alloc::arena::Arena<compiler::front::parse::TypeAst> as Index>::index<compiler::front::parse::TypeAst> */
u8 * tl_std_alloc_arena__index__ce7b77bf(u8 *p0, const u8 *p1){
 u64 v4=0;
 u8 *v3=0,*v5=0;
 u64 v1[1];
 tl_memcpy(v1,p1,4u);
 v3=p0;
 v4=tl_std_alloc_arena__as_usize__03f0529e((u8*)v1);
 v5=tl_ld_ptr(tl_ptr_add(v3,0UL));
 tl_bounds((u64)(v4),tl_ld_u64(tl_ptr_add(v3,16UL)));
 return tl_ptr_add(v5,(u64)(v4)*120UL);
}
/* <std::alloc::arena::IdRange<compiler::front::parse::AttrAst>>::len<compiler::front::parse::AttrAst> */
u32 tl_std_alloc_arena__len__10a68287(const u8 *p0){
 u64 v0[1];
 tl_memcpy(v0,p0,8u);
 return tl_ld_u32(tl_ptr_add((u8*)v0,4UL));
}
/* <std::alloc::arena::IdRange<compiler::front::parse::AttrAst>>::new<compiler::front::parse::AttrAst> */
void tl_std_alloc_arena__new__2fa31200(u8 *__ret, u32 p0, u32 p1){
 u64 v2[1];
 memset((u8*)v2,0,8u);
 tl_st_u32((u8*)v2,p0);
 tl_st_u32(tl_ptr_add((u8*)v2,4UL),p1);
 tl_memcpy(__ret,(u8*)v2,8u);
 return;
}
/* <std::alloc::arena::IdRange<compiler::front::parse::AttrAst>>::start<compiler::front::parse::AttrAst> */
u32 tl_std_alloc_arena__start__230c4ad0(const u8 *p0){
 u64 v0[1];
 tl_memcpy(v0,p0,8u);
 return tl_ld_u32((u8*)v0);
}
/* <std::alloc::arena::Arena<compiler::front::parse::Clause>>::with_capacity<compiler::front::parse::Clause> */
void tl_std_alloc_arena__with_capacity__53db5d3f(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__cb3a6db6((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::MatchArm>>::with_capacity<compiler::front::parse::MatchArm> */
void tl_std_alloc_arena__with_capacity__71bd2cc7(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__299e689e((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Item>>::with_capacity<compiler::front::parse::Item> */
void tl_std_alloc_arena__with_capacity__a1d61a9d(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__93f14b58((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Pat>>::with_capacity<compiler::front::parse::Pat> */
void tl_std_alloc_arena__with_capacity__ac88ee81(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__c02beeae((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::TypeAst>>::with_capacity<compiler::front::parse::TypeAst> */
void tl_std_alloc_arena__with_capacity__b0f74e08(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__76db62ff((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::AttrAst>>::with_capacity<compiler::front::parse::AttrAst> */
void tl_std_alloc_arena__with_capacity__d16cbfc5(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__c4a24a32((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Expr>>::with_capacity<compiler::front::parse::Expr> */
void tl_std_alloc_arena__with_capacity__d3e319ad(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__cc061fec((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::arena::Arena<compiler::front::parse::Block>>::with_capacity<compiler::front::parse::Block> */
void tl_std_alloc_arena__with_capacity__f3177729(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__32f9df12((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
