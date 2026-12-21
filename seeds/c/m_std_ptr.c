/* module: std::ptr */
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
static u64 tl_wadd_u64(u64 a,u64 b){return a+b;}
extern u8 * tl_lang_ptr__add__00138e4c(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__02685ef0(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__028b1049(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__041ee0b9(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__0462161a(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__05566e67(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__05e12f38(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__0c74ea98(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__0da9d539(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__115c4f88(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__12cff264(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__13248446(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__16ab136b(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__1bb08a74(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__24d7fad2(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__28871510(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__28eb8098(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__29a4efb7(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__31f6ee8b(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__368fa8d9(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__48ecb63e(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__4e61f97e(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__5cac9763(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__5d8b958f(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__62b25703(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__6f1c913a(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__7262eb4f(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__821b7aef(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__855ffce9(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__d5653472(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__add__d8516cf1(u8 *p0, u64 p1);
extern u8 * tl_lang_ptr__cast__0035124f(u8 *p0);
extern void tl_lang_ptr__prim_store__045cc9c1(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__0c166fb0(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__2a6c3def(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__2ff68d49(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__58f0110f(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__80d5f98f(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__prim_store__e1f0b7ef(u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__0ba83aa0(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__1d87eeaa(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__2b70f128(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__37530254(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__4d4498c8(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__da51d6cc(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__replace__dfa280af(u8 *__ret, u8 *p0, const u8 *p1);
extern void tl_lang_ptr__take__028bd506(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__0432f5de(u8 *__ret, u8 *p0);
extern u64 tl_lang_ptr__take__06ac6d8c(u8 *p0);
extern void tl_lang_ptr__take__1fff8d3e(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__2540b2e2(u8 *__ret, u8 *p0);
extern u8 tl_lang_ptr__take__32a1ea70(u8 *p0);
extern void tl_lang_ptr__take__36cdd564(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__54260e24(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__547e96e8(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__642a16ee(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__88a4508c(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__8b807f30(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__8d6328ea(u8 *__ret, u8 *p0);
extern u32 tl_lang_ptr__take__b0dee6f8(u8 *p0);
extern void tl_lang_ptr__take__b0e0a1ce(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__take__c8cd3b5e(u8 *__ret, u8 *p0);
extern void tl_lang_ptr__write__8dd446b3(u8 *p0, u8 p1);
extern void tl_std_mem__drop__0778df31(u8 p0);
extern void tl_std_mem__drop__4802c8b3(u64 p0);
u8 * tl_std_ptr__as_ref_at__026f0ee2(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__045ac1f6(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__078c631a(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__0a1c814c(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__0a714922(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__0ab6c284(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__0f5113fc(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__16302bbe(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__165eabee(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__22ad7282(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__2672a7cc(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__26a810cc(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__3196bc6c(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__33482be2(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__3d5a261a(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__3dcd07aa(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__3e20436c(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__3e6171b4(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__5503ce20(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__56ce174a(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__5aa1625a(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__5f254e1c(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__73c5df44(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__89d221bc(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__b481e516(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__bbba116c(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__bc432aec(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__cc2a39b8(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__e45e5322(u8 *p0, u64 p1);
u8 * tl_std_ptr__as_ref_at__e5089ff2(u8 *p0, u64 p1);
void tl_std_ptr__drop_prefix__4a95be72(u8 *p0, u64 p1);
void tl_std_ptr__drop_prefix__f8b267ee(u8 *p0, u64 p1);
void tl_std_ptr__move_nonoverlapping__02d5f4c7(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__02d84857(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__0627b359(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__066de637(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__06b4278f(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__09a15bf7(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__0d53cad9(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__0e789071(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__0eeb4bd1(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__0faa85f5(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__1019e335(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__152eefb7(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__17fca4dd(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__189c5b49(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__1b0198b1(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__20fc0339(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__21bc39bf(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__270a1f6f(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__28d56bf1(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__30e63487(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__4a6203f7(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__4b4b55ff(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__59fb99f5(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__5bedbb91(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__66dc5857(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__6c2f865d(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__6dbef0a5(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__75ed1421(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__7cbffe57(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__7ec1ad31(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__a7dff151(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__b819cd61(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__bba474cd(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__c771a227(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__cd02de2f(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__dcd08657(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__dfbec8cf(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__move_nonoverlapping__fb3cc981(u8 *p0, u8 *p1, u64 p2);
void tl_std_ptr__replace_at__0439ed86(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__replace_at__4867068e(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__replace_at__6df4e6f4(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__replace_at__9af8efd7(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__replace_at__9f87ae97(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__replace_at__a99a46ee(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__replace_at__ed870699(u8 *__ret, u8 *p0, u64 p1, const u8 *p2);
u8 tl_std_ptr__take_at__1c1b141b(u8 *p0, u64 p1);
void tl_std_ptr__take_at__1c7ca61f(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__2144d9b5(u8 *__ret, u8 *p0, u64 p1);
u32 tl_std_ptr__take_at__22391e4d(u8 *p0, u64 p1);
void tl_std_ptr__take_at__29e28ce5(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__33d932ed(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__34b247bf(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__41473e3d(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__45ebc1e9(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__5063f37b(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__5d5e0e71(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__649aa13f(u8 *__ret, u8 *p0, u64 p1);
u64 tl_std_ptr__take_at__8f0b96a1(u8 *p0, u64 p1);
void tl_std_ptr__take_at__a5dad705(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__dd7e660f(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__take_at__ed3929af(u8 *__ret, u8 *p0, u64 p1);
void tl_std_ptr__write_at__0033e15c(u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__write_at__0427e0fc(u8 *p0, u64 p1, u8 p2);
void tl_std_ptr__write_at__1c314b4a(u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__write_at__422ffe68(u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__write_at__7d4c77f0(u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__write_at__a4c6132e(u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__write_at__b972ee6a(u8 *p0, u64 p1, const u8 *p2);
void tl_std_ptr__write_at__e6bd7bc4(u8 *p0, u64 p1, const u8 *p2);

/* <*const u8>::as_ref_at<u8> */
u8 * tl_std_ptr__as_ref_at__026f0ee2(u8 *p0, u64 p1){
 return tl_lang_ptr__add__16ab136b(p0,p1);
}
/* <*const std::alloc::hashmap::Bucket<u64, usize>>::as_ref_at<std::alloc::hashmap::Bucket<u64, usize>> */
u8 * tl_std_ptr__as_ref_at__045ac1f6(u8 *p0, u64 p1){
 return tl_lang_ptr__add__05566e67(p0,p1);
}
/* <*const compiler::front::parse::HandlerArm>::as_ref_at<compiler::front::parse::HandlerArm> */
u8 * tl_std_ptr__as_ref_at__078c631a(u8 *p0, u64 p1){
 return tl_lang_ptr__add__d8516cf1(p0,p1);
}
/* <*const std::alloc::hashmap::Bucket<u32, u32>>::as_ref_at<std::alloc::hashmap::Bucket<u32, u32>> */
u8 * tl_std_ptr__as_ref_at__0a1c814c(u8 *p0, u64 p1){
 return tl_lang_ptr__add__821b7aef(p0,p1);
}
/* <*mut compiler::obj::elf::ObjSymbol>::as_ref_at<compiler::obj::elf::ObjSymbol> */
u8 * tl_std_ptr__as_ref_at__0a714922(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__3e20436c(v2,p1);
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::as_ref_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
u8 * tl_std_ptr__as_ref_at__0ab6c284(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__165eabee(v2,p1);
}
/* <*mut compiler::front::parse::Stmt>::as_ref_at<compiler::front::parse::Stmt> */
u8 * tl_std_ptr__as_ref_at__0f5113fc(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__3dcd07aa(v2,p1);
}
/* <*const compiler::front::parse::TypeAst>::as_ref_at<compiler::front::parse::TypeAst> */
u8 * tl_std_ptr__as_ref_at__16302bbe(u8 *p0, u64 p1){
 return tl_lang_ptr__add__368fa8d9(p0,p1);
}
/* <*const std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::as_ref_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
u8 * tl_std_ptr__as_ref_at__165eabee(u8 *p0, u64 p1){
 return tl_lang_ptr__add__028b1049(p0,p1);
}
/* <*mut compiler::front::parse::AttrAst>::as_ref_at<compiler::front::parse::AttrAst> */
u8 * tl_std_ptr__as_ref_at__22ad7282(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__bbba116c(v2,p1);
}
/* <*mut std::alloc::hashmap::Bucket<u64, u32>>::as_ref_at<std::alloc::hashmap::Bucket<u64, u32>> */
u8 * tl_std_ptr__as_ref_at__2672a7cc(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__045ac1f6(v2,p1);
}
/* <*mut std::alloc::hashmap::Bucket<u64, std::alloc::string::String>>::as_ref_at<std::alloc::hashmap::Bucket<u64, std::alloc::string::String>> */
u8 * tl_std_ptr__as_ref_at__26a810cc(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__3d5a261a(v2,p1);
}
/* <*const compiler::front::parse::Pat>::as_ref_at<compiler::front::parse::Pat> */
u8 * tl_std_ptr__as_ref_at__3196bc6c(u8 *p0, u64 p1){
 return tl_lang_ptr__add__5cac9763(p0,p1);
}
/* <*mut compiler::front::parse::Item>::as_ref_at<compiler::front::parse::Item> */
u8 * tl_std_ptr__as_ref_at__33482be2(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__cc2a39b8(v2,p1);
}
/* <*const std::alloc::hashmap::Bucket<u64, std::alloc::string::String>>::as_ref_at<std::alloc::hashmap::Bucket<u64, std::alloc::string::String>> */
u8 * tl_std_ptr__as_ref_at__3d5a261a(u8 *p0, u64 p1){
 return tl_lang_ptr__add__0da9d539(p0,p1);
}
/* <*const compiler::front::parse::Stmt>::as_ref_at<compiler::front::parse::Stmt> */
u8 * tl_std_ptr__as_ref_at__3dcd07aa(u8 *p0, u64 p1){
 return tl_lang_ptr__add__29a4efb7(p0,p1);
}
/* <*const compiler::front::parse::MatchArm>::as_ref_at<compiler::front::parse::MatchArm> */
u8 * tl_std_ptr__as_ref_at__3e20436c(u8 *p0, u64 p1){
 return tl_lang_ptr__add__31f6ee8b(p0,p1);
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>::as_ref_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>> */
u8 * tl_std_ptr__as_ref_at__3e6171b4(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__b481e516(v2,p1);
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>>::as_ref_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>> */
u8 * tl_std_ptr__as_ref_at__5503ce20(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__56ce174a(v2,p1);
}
/* <*const std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>>::as_ref_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>> */
u8 * tl_std_ptr__as_ref_at__56ce174a(u8 *p0, u64 p1){
 return tl_lang_ptr__add__041ee0b9(p0,p1);
}
/* <*mut compiler::front::parse::Block>::as_ref_at<compiler::front::parse::Block> */
u8 * tl_std_ptr__as_ref_at__5aa1625a(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__73c5df44(v2,p1);
}
/* <*mut compiler::front::parse::HandlerArm>::as_ref_at<compiler::front::parse::HandlerArm> */
u8 * tl_std_ptr__as_ref_at__5f254e1c(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__078c631a(v2,p1);
}
/* <*const compiler::front::parse::Block>::as_ref_at<compiler::front::parse::Block> */
u8 * tl_std_ptr__as_ref_at__73c5df44(u8 *p0, u64 p1){
 return tl_lang_ptr__add__62b25703(p0,p1);
}
/* <*mut compiler::front::parse::TypeAst>::as_ref_at<compiler::front::parse::TypeAst> */
u8 * tl_std_ptr__as_ref_at__89d221bc(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__16302bbe(v2,p1);
}
/* <*const std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>>::as_ref_at<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::vec::Vec<(usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>> */
u8 * tl_std_ptr__as_ref_at__b481e516(u8 *p0, u64 p1){
 return tl_lang_ptr__add__7262eb4f(p0,p1);
}
/* <*const compiler::front::parse::AttrAst>::as_ref_at<compiler::front::parse::AttrAst> */
u8 * tl_std_ptr__as_ref_at__bbba116c(u8 *p0, u64 p1){
 return tl_lang_ptr__add__5d8b958f(p0,p1);
}
/* <*mut u8>::as_ref_at<u8> */
u8 * tl_std_ptr__as_ref_at__bc432aec(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__026f0ee2(v2,p1);
}
/* <*const compiler::front::parse::Item>::as_ref_at<compiler::front::parse::Item> */
u8 * tl_std_ptr__as_ref_at__cc2a39b8(u8 *p0, u64 p1){
 return tl_lang_ptr__add__855ffce9(p0,p1);
}
/* <*mut std::alloc::hashmap::Bucket<u32, u32>>::as_ref_at<std::alloc::hashmap::Bucket<u32, u32>> */
u8 * tl_std_ptr__as_ref_at__e45e5322(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__0a1c814c(v2,p1);
}
/* <*mut compiler::front::parse::Pat>::as_ref_at<compiler::front::parse::Pat> */
u8 * tl_std_ptr__as_ref_at__e5089ff2(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__cast__0035124f(p0);
 return tl_std_ptr__as_ref_at__3196bc6c(v2,p1);
}
/* std::ptr::drop_prefix<u8> */
void tl_std_ptr__drop_prefix__4a95be72(u8 *p0, u64 p1){
 u8 v6=0;
 u64 v3=0,v4=0;
 v3=0UL;
 v4=p1;
L0:;
 if((v3)>=(v4)) goto L2;
 v6=tl_std_ptr__take_at__1c1b141b(p0,v3);
 tl_std_mem__drop__0778df31(v6);
 v3=tl_wadd_u64(v3,1UL);
 goto L0;
L2:;
 return;
}
/* std::ptr::drop_prefix<usize> */
void tl_std_ptr__drop_prefix__f8b267ee(u8 *p0, u64 p1){
 u64 v3=0,v4=0,v6=0;
 v3=0UL;
 v4=p1;
L0:;
 if((v3)>=(v4)) goto L2;
 v6=tl_std_ptr__take_at__8f0b96a1(p0,v3);
 tl_std_mem__drop__4802c8b3(v6);
 v3=tl_wadd_u64(v3,1UL);
 goto L0;
L2:;
 return;
}
/* <*mut compiler::front::parse::TraitMember>::move_nonoverlapping<compiler::front::parse::TraitMember> */
void tl_std_ptr__move_nonoverlapping__02d5f4c7(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 552UL));
}
/* <*mut compiler::passes::plugin_wire::FunFrameLayout>::move_nonoverlapping<compiler::passes::plugin_wire::FunFrameLayout> */
void tl_std_ptr__move_nonoverlapping__02d84857(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 80UL));
}
/* <*mut compiler::front::parse::MatchArm>::move_nonoverlapping<compiler::front::parse::MatchArm> */
void tl_std_ptr__move_nonoverlapping__0627b359(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 104UL));
}
/* <*mut compiler::obj::elf::ObjRelocEntry>::move_nonoverlapping<compiler::obj::elf::ObjRelocEntry> */
void tl_std_ptr__move_nonoverlapping__066de637(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 40UL));
}
/* <*mut compiler::front::parse::FieldDeclAst>::move_nonoverlapping<compiler::front::parse::FieldDeclAst> */
void tl_std_ptr__move_nonoverlapping__06b4278f(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 176UL));
}
/* <*mut compiler::driver::a64_lower::LocalEntry>::move_nonoverlapping<compiler::driver::a64_lower::LocalEntry> */
void tl_std_ptr__move_nonoverlapping__09a15bf7(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 48UL));
}
/* <*mut std::alloc::arena::Id<compiler::front::parse::Block>>::move_nonoverlapping<std::alloc::arena::Id<compiler::front::parse::Block>> */
void tl_std_ptr__move_nonoverlapping__0d53cad9(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 4UL));
}
/* <*mut std::alloc::string::String>::move_nonoverlapping<std::alloc::string::String> */
void tl_std_ptr__move_nonoverlapping__0e789071(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 24UL));
}
/* <*mut compiler::front::parse::AttrArgAst>::move_nonoverlapping<compiler::front::parse::AttrArgAst> */
void tl_std_ptr__move_nonoverlapping__0eeb4bd1(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 32UL));
}
/* <*mut lang::option::Option<u32>>::move_nonoverlapping<lang::option::Option<u32>> */
void tl_std_ptr__move_nonoverlapping__0faa85f5(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 8UL));
}
/* <*mut compiler::front::parse::FieldPatAst>::move_nonoverlapping<compiler::front::parse::FieldPatAst> */
void tl_std_ptr__move_nonoverlapping__1019e335(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 112UL));
}
/* <*mut (usize, usize)>::move_nonoverlapping<(usize, usize)> */
void tl_std_ptr__move_nonoverlapping__152eefb7(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 16UL));
}
/* <*mut compiler::front::parse::AttrAst>::move_nonoverlapping<compiler::front::parse::AttrAst> */
void tl_std_ptr__move_nonoverlapping__17fca4dd(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 96UL));
}
/* <*mut compiler::driver::workspace::ExportedItem>::move_nonoverlapping<compiler::driver::workspace::ExportedItem> */
void tl_std_ptr__move_nonoverlapping__189c5b49(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 72UL));
}
/* <*mut machine::a64::emit::EmittedFun>::move_nonoverlapping<machine::a64::emit::EmittedFun> */
void tl_std_ptr__move_nonoverlapping__1b0198b1(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 288UL));
}
/* <*mut compiler::front::lex::Token>::move_nonoverlapping<compiler::front::lex::Token> */
void tl_std_ptr__move_nonoverlapping__20fc0339(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 64UL));
}
/* <*mut compiler::driver::a64_mono::MonoExtraFile>::move_nonoverlapping<compiler::driver::a64_mono::MonoExtraFile> */
void tl_std_ptr__move_nonoverlapping__21bc39bf(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 432UL));
}
/* <*mut compiler::front::lex::FmtHoleSeg>::move_nonoverlapping<compiler::front::lex::FmtHoleSeg> */
void tl_std_ptr__move_nonoverlapping__270a1f6f(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 20UL));
}
/* <*mut compiler::front::parse::Clause>::move_nonoverlapping<compiler::front::parse::Clause> */
void tl_std_ptr__move_nonoverlapping__28d56bf1(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 160UL));
}
/* <*mut compiler::driver::workspace::LoadedFile>::move_nonoverlapping<compiler::driver::workspace::LoadedFile> */
void tl_std_ptr__move_nonoverlapping__30e63487(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 248UL));
}
/* <*mut compiler::front::lex::Span>::move_nonoverlapping<compiler::front::lex::Span> */
void tl_std_ptr__move_nonoverlapping__4a6203f7(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 12UL));
}
/* <*mut compiler::front::parse::ClosureParamAst>::move_nonoverlapping<compiler::front::parse::ClosureParamAst> */
void tl_std_ptr__move_nonoverlapping__4b4b55ff(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 88UL));
}
/* <*mut compiler::front::parse::Pat>::move_nonoverlapping<compiler::front::parse::Pat> */
void tl_std_ptr__move_nonoverlapping__59fb99f5(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 256UL));
}
/* <*mut compiler::driver::workspace::FlatUseEntry>::move_nonoverlapping<compiler::driver::workspace::FlatUseEntry> */
void tl_std_ptr__move_nonoverlapping__5bedbb91(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 56UL));
}
/* <*mut compiler::front::parse::BoundAst>::move_nonoverlapping<compiler::front::parse::BoundAst> */
void tl_std_ptr__move_nonoverlapping__66dc5857(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 168UL));
}
/* <*mut compiler::driver::c_lower::CEmitFn>::move_nonoverlapping<compiler::driver::c_lower::CEmitFn> */
void tl_std_ptr__move_nonoverlapping__6c2f865d(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 200UL));
}
/* <*mut compiler::front::parse::Block>::move_nonoverlapping<compiler::front::parse::Block> */
void tl_std_ptr__move_nonoverlapping__6dbef0a5(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 28UL));
}
/* <*mut compiler::front::parse::VariantAst>::move_nonoverlapping<compiler::front::parse::VariantAst> */
void tl_std_ptr__move_nonoverlapping__75ed1421(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 136UL));
}
/* <*mut compiler::front::parse::TypeAst>::move_nonoverlapping<compiler::front::parse::TypeAst> */
void tl_std_ptr__move_nonoverlapping__7cbffe57(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 120UL));
}
/* <*mut bool>::move_nonoverlapping<bool> */
void tl_std_ptr__move_nonoverlapping__7ec1ad31(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 1UL));
}
/* <*mut compiler::driver::workspace::LoadedCrate>::move_nonoverlapping<compiler::driver::workspace::LoadedCrate> */
void tl_std_ptr__move_nonoverlapping__a7dff151(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 1016UL));
}
/* <*mut compiler::driver::workspace::CratePlanNode>::move_nonoverlapping<compiler::driver::workspace::CratePlanNode> */
void tl_std_ptr__move_nonoverlapping__b819cd61(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 640UL));
}
/* <*mut compiler::front::parse::EffectMember>::move_nonoverlapping<compiler::front::parse::EffectMember> */
void tl_std_ptr__move_nonoverlapping__bba474cd(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 496UL));
}
/* <*mut compiler::driver::a64_mono::MonoFnInst>::move_nonoverlapping<compiler::driver::a64_mono::MonoFnInst> */
void tl_std_ptr__move_nonoverlapping__c771a227(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 208UL));
}
/* <*mut compiler::driver::a64_mono::MonoFile>::move_nonoverlapping<compiler::driver::a64_mono::MonoFile> */
void tl_std_ptr__move_nonoverlapping__cd02de2f(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 184UL));
}
/* <*mut compiler::front::parse::TupleFieldAst>::move_nonoverlapping<compiler::front::parse::TupleFieldAst> */
void tl_std_ptr__move_nonoverlapping__dcd08657(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 144UL));
}
/* <*mut compiler::front::parse::HandlerArm>::move_nonoverlapping<compiler::front::parse::HandlerArm> */
void tl_std_ptr__move_nonoverlapping__dfbec8cf(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 152UL));
}
/* <*mut compiler::front::lex::FmtPiece>::move_nonoverlapping<compiler::front::lex::FmtPiece> */
void tl_std_ptr__move_nonoverlapping__fb3cc981(u8 *p0, u8 *p1, u64 p2){
 if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * 224UL));
}
/* <*mut std::alloc::hashmap::Bucket<u32, u32>>::replace_at<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_std_ptr__replace_at__0439ed86(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[2],v4[2];
 tl_memcpy(v2,p2,12u);
 v3=tl_lang_ptr__add__6f1c913a(p0,p1);
 tl_lang_ptr__replace__dfa280af((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,12u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, u32>>::replace_at<std::alloc::hashmap::Bucket<std::alloc::string::String, u32>> */
void tl_std_ptr__replace_at__4867068e(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[5],v4[5];
 tl_memcpy(v2,p2,40u);
 v3=tl_lang_ptr__add__12cff264(p0,p1);
 tl_lang_ptr__replace__0ba83aa0((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,40u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<u64, door::types::FunId>>::replace_at<std::alloc::hashmap::Bucket<u64, door::types::FunId>> */
void tl_std_ptr__replace_at__6df4e6f4(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[3],v4[3];
 tl_memcpy(v2,p2,24u);
 v3=tl_lang_ptr__add__28871510(p0,p1);
 tl_lang_ptr__replace__2b70f128((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,24u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>>::replace_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>> */
void tl_std_ptr__replace_at__9af8efd7(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[6],v4[6];
 tl_memcpy(v2,p2,48u);
 v3=tl_lang_ptr__add__4e61f97e(p0,p1);
 tl_lang_ptr__replace__4d4498c8((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,48u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::replace_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
void tl_std_ptr__replace_at__9f87ae97(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[10],v4[10];
 tl_memcpy(v2,p2,80u);
 v3=tl_lang_ptr__add__48ecb63e(p0,p1);
 tl_lang_ptr__replace__37530254((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,80u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::string::String>>::replace_at<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::string::String>> */
void tl_std_ptr__replace_at__a99a46ee(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[7],v4[7];
 tl_memcpy(v2,p2,56u);
 v3=tl_lang_ptr__add__28eb8098(p0,p1);
 tl_lang_ptr__replace__1d87eeaa((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,56u);
 return;
}
/* <*mut (std::alloc::string::String, bool)>::replace_at<(std::alloc::string::String, bool)> */
void tl_std_ptr__replace_at__ed870699(u8 *__ret, u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[4],v4[4];
 tl_memcpy(v2,p2,32u);
 v3=tl_lang_ptr__add__0c74ea98(p0,p1);
 tl_lang_ptr__replace__da51d6cc((u8*)v4,v3,(u8*)v2);
 tl_memcpy(__ret,(u8*)v4,32u);
 return;
}
/* <*mut u8>::take_at<u8> */
u8 tl_std_ptr__take_at__1c1b141b(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__add__13248446(p0,p1);
 return tl_lang_ptr__take__32a1ea70(v2);
}
/* <*mut compiler::front::parse::Item>::take_at<compiler::front::parse::Item> */
void tl_std_ptr__take_at__1c7ca61f(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[69],v4[69];
 v2=tl_lang_ptr__add__24d7fad2(p0,p1);
 tl_lang_ptr__take__028bd506((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,552u);
 tl_memcpy(__ret,(u8*)v4,552u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::take_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
void tl_std_ptr__take_at__2144d9b5(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[10],v4[10];
 v2=tl_lang_ptr__add__48ecb63e(p0,p1);
 tl_lang_ptr__take__547e96e8((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,80u);
 tl_memcpy(__ret,(u8*)v4,80u);
 return;
}
/* <*mut u32>::take_at<u32> */
u32 tl_std_ptr__take_at__22391e4d(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__add__1bb08a74(p0,p1);
 return tl_lang_ptr__take__b0dee6f8(v2);
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::string::String>>::take_at<std::alloc::hashmap::Bucket<std::alloc::string::String, std::alloc::string::String>> */
void tl_std_ptr__take_at__29e28ce5(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[7],v4[7];
 v2=tl_lang_ptr__add__28eb8098(p0,p1);
 tl_lang_ptr__take__54260e24((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,56u);
 tl_memcpy(__ret,(u8*)v4,56u);
 return;
}
/* <*mut compiler::driver::a64_lower::LocalEntry>::take_at<compiler::driver::a64_lower::LocalEntry> */
void tl_std_ptr__take_at__33d932ed(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[6],v4[6];
 v2=tl_lang_ptr__add__4e61f97e(p0,p1);
 tl_lang_ptr__take__642a16ee((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,48u);
 tl_memcpy(__ret,(u8*)v4,48u);
 return;
}
/* <*mut compiler::driver::workspace::CratePlanNode>::take_at<compiler::driver::workspace::CratePlanNode> */
void tl_std_ptr__take_at__34b247bf(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[80],v4[80];
 v2=tl_lang_ptr__add__0462161a(p0,p1);
 tl_lang_ptr__take__0432f5de((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,640u);
 tl_memcpy(__ret,(u8*)v4,640u);
 return;
}
/* <*mut compiler::driver::a64_lower::FailFrameEntry>::take_at<compiler::driver::a64_lower::FailFrameEntry> */
void tl_std_ptr__take_at__41473e3d(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[5],v4[5];
 v2=tl_lang_ptr__add__12cff264(p0,p1);
 tl_lang_ptr__take__2540b2e2((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,40u);
 tl_memcpy(__ret,(u8*)v4,40u);
 return;
}
/* <*mut compiler::driver::c_lower::CLocal>::take_at<compiler::driver::c_lower::CLocal> */
void tl_std_ptr__take_at__45ebc1e9(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[9],v4[9];
 v2=tl_lang_ptr__add__115c4f88(p0,p1);
 tl_lang_ptr__take__36cdd564((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,72u);
 tl_memcpy(__ret,(u8*)v4,72u);
 return;
}
/* <*mut std::alloc::vec::Vec<std::alloc::arena::Id<compiler::front::parse::Block>>>::take_at<std::alloc::vec::Vec<std::alloc::arena::Id<compiler::front::parse::Block>>> */
void tl_std_ptr__take_at__5063f37b(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[3],v4[3];
 v2=tl_lang_ptr__add__28871510(p0,p1);
 tl_lang_ptr__take__1fff8d3e((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v4,24u);
 return;
}
/* <*mut (u32, u32, usize)>::take_at<(u32, u32, usize)> */
void tl_std_ptr__take_at__5d5e0e71(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[2],v4[2];
 v2=tl_lang_ptr__add__00138e4c(p0,p1);
 tl_lang_ptr__take__8d6328ea((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,16u);
 tl_memcpy(__ret,(u8*)v4,16u);
 return;
}
/* <*mut machine::a64::emit::EmittedFun>::take_at<machine::a64::emit::EmittedFun> */
void tl_std_ptr__take_at__649aa13f(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[36],v4[36];
 v2=tl_lang_ptr__add__d5653472(p0,p1);
 tl_lang_ptr__take__b0e0a1ce((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,288u);
 tl_memcpy(__ret,(u8*)v4,288u);
 return;
}
/* <*mut usize>::take_at<usize> */
u64 tl_std_ptr__take_at__8f0b96a1(u8 *p0, u64 p1){
 u8 *v2=0;
 v2=tl_lang_ptr__add__05e12f38(p0,p1);
 return tl_lang_ptr__take__06ac6d8c(v2);
}
/* <*mut std::alloc::hashmap::Bucket<u32, u32>>::take_at<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_std_ptr__take_at__a5dad705(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[2],v4[2];
 v2=tl_lang_ptr__add__6f1c913a(p0,p1);
 tl_lang_ptr__take__8b807f30((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,12u);
 tl_memcpy(__ret,(u8*)v4,12u);
 return;
}
/* <*mut (std::alloc::string::String, bool)>::take_at<(std::alloc::string::String, bool)> */
void tl_std_ptr__take_at__dd7e660f(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[4],v4[4];
 v2=tl_lang_ptr__add__0c74ea98(p0,p1);
 tl_lang_ptr__take__88a4508c((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,32u);
 tl_memcpy(__ret,(u8*)v4,32u);
 return;
}
/* <*mut compiler::driver::a64_lower::LoopEntry>::take_at<compiler::driver::a64_lower::LoopEntry> */
void tl_std_ptr__take_at__ed3929af(u8 *__ret, u8 *p0, u64 p1){
 u8 *v2=0;
 u64 v3[14],v4[14];
 v2=tl_lang_ptr__add__02685ef0(p0,p1);
 tl_lang_ptr__take__c8cd3b5e((u8*)v3,v2);
 tl_memmove((u8*)v4,(u8*)v3,112u);
 tl_memcpy(__ret,(u8*)v4,112u);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, u64>>::write_at<std::alloc::hashmap::Bucket<std::alloc::string::String, u64>> */
void tl_std_ptr__write_at__0033e15c(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[5];
 tl_memcpy(v2,p2,40u);
 v3=tl_lang_ptr__add__12cff264(p0,p1);
 tl_lang_ptr__prim_store__045cc9c1(v3,(u8*)v2);
 return;
}
/* <*mut u8>::write_at<u8> */
void tl_std_ptr__write_at__0427e0fc(u8 *p0, u64 p1, u8 p2){
 u8 *v3=0;
 v3=tl_lang_ptr__add__13248446(p0,p1);
 tl_lang_ptr__write__8dd446b3(v3,p2);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>>::write_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>)>> */
void tl_std_ptr__write_at__1c314b4a(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[6];
 tl_memcpy(v2,p2,48u);
 v3=tl_lang_ptr__add__4e61f97e(p0,p1);
 tl_lang_ptr__prim_store__58f0110f(v3,(u8*)v2);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>>::write_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (usize, std::alloc::arena::Id<compiler::front::parse::Item>, usize)>> */
void tl_std_ptr__write_at__422ffe68(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[7];
 tl_memcpy(v2,p2,56u);
 v3=tl_lang_ptr__add__28eb8098(p0,p1);
 tl_lang_ptr__prim_store__2a6c3def(v3,(u8*)v2);
 return;
}
/* <*mut (std::alloc::string::String, bool)>::write_at<(std::alloc::string::String, bool)> */
void tl_std_ptr__write_at__7d4c77f0(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[4];
 tl_memcpy(v2,p2,32u);
 v3=tl_lang_ptr__add__0c74ea98(p0,p1);
 tl_lang_ptr__prim_store__2ff68d49(v3,(u8*)v2);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>>::write_at<std::alloc::hashmap::Bucket<std::alloc::string::String, (std::alloc::string::String, std::alloc::string::String)>> */
void tl_std_ptr__write_at__a4c6132e(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[10];
 tl_memcpy(v2,p2,80u);
 v3=tl_lang_ptr__add__48ecb63e(p0,p1);
 tl_lang_ptr__prim_store__e1f0b7ef(v3,(u8*)v2);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<u64, usize>>::write_at<std::alloc::hashmap::Bucket<u64, usize>> */
void tl_std_ptr__write_at__b972ee6a(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[3];
 tl_memcpy(v2,p2,24u);
 v3=tl_lang_ptr__add__28871510(p0,p1);
 tl_lang_ptr__prim_store__80d5f98f(v3,(u8*)v2);
 return;
}
/* <*mut std::alloc::hashmap::Bucket<u32, u32>>::write_at<std::alloc::hashmap::Bucket<u32, u32>> */
void tl_std_ptr__write_at__e6bd7bc4(u8 *p0, u64 p1, const u8 *p2){
 u8 *v3=0;
 u64 v2[2];
 tl_memcpy(v2,p2,12u);
 v3=tl_lang_ptr__add__6f1c913a(p0,p1);
 tl_lang_ptr__prim_store__0c166fb0(v3,(u8*)v2);
 return;
}
