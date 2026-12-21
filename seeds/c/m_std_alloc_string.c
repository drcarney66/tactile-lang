/* module: std::alloc::string */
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
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
extern u64 tl_compiler_driver_a64_lower__cur_word__f53132de(u8 *p0);
extern void tl_lang_array__as_slice__c7fb98e7(u8 *__ret, u8 *p0);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
extern void tl_lang_slice__sub_slice__28e88e8c(u8 *__ret, const u8 *p0, u64 p1, u64 p2);
extern void tl_lang_str__as_bytes__21a51809(u8 *__ret, const u8 *p0);
extern void tl_std_alloc_vec__as_slice__0fc2f43a(u8 *__ret, u8 *p0);
extern void tl_std_alloc_vec__clone__d0c272a3(u8 *__ret, u8 *p0);
extern u8 tl_std_alloc_vec__eq__0afa8d2f(u8 *p0, u8 *p1);
extern void tl_std_alloc_vec__extend_from_slice__76c92a68(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__new__3424ebb3(u8 *__ret);
extern void tl_std_alloc_vec__with_capacity__08689df3(u8 *__ret, u64 p0);
extern void tl_std_char__encode_utf8_array__b14d662b(u8 *__ret, u32 p0);
extern void tl_std_hash__hash__fecb4500(u8 *__ret, const u8 *p0, const u8 *p1);
extern void tl_std_str__validate_utf8(u8 *__ret, const u8 *p0);
void tl_std_alloc_string__as_bytes__2cdecbf5(u8 *__ret, u8 *p0);
void tl_std_alloc_string__as_str__cd2c67dd(u8 *__ret, u8 *p0);
void tl_std_alloc_string__clone__1e728388(u8 *__ret, u8 *p0);
u8 tl_std_alloc_string__eq__c6969b76(u8 *p0, u8 *p1);
void tl_std_alloc_string__from_str__51524dc5(u8 *__ret, const u8 *p0);
void tl_std_alloc_string__from_utf8__1e65ae45(u8 *__ret, const u8 *p0);
void tl_std_alloc_string__hash__16fb3418(u8 *__ret, u8 *p0, const u8 *p1);
u8 tl_std_alloc_string__is_empty__f7b6570c(u8 *p0);
void tl_std_alloc_string__new__ac7efe1a(u8 *__ret);
void tl_std_alloc_string__push__8b338d2b(u8 *p0, u32 p1);
void tl_std_alloc_string__push_str__3eb0ebca(u8 *p0, const u8 *p1);
void tl_std_alloc_string__with_capacity__33d9c6e3(u8 *__ret, u64 p0);

/* <std::alloc::string::String>::as_bytes */
void tl_std_alloc_string__as_bytes__2cdecbf5(u8 *__ret, u8 *p0){
 u64 v4[2];
 tl_std_alloc_vec__as_slice__0fc2f43a((u8*)v4,p0);
 tl_memcpy(__ret,(u8*)v4,16u);
 return;
}
/* <std::alloc::string::String>::as_str */
void tl_std_alloc_string__as_str__cd2c67dd(u8 *__ret, u8 *p0){
 u64 v4[2],v5[2];
 tl_std_alloc_vec__as_slice__0fc2f43a((u8*)v4,p0);
 tl_lang_str__as_bytes__21a51809((u8*)v5,(u8*)v4);
 tl_memcpy(__ret,(u8*)v5,16u);
 return;
}
/* <std::alloc::string::String as Clone>::clone */
void tl_std_alloc_string__clone__1e728388(u8 *__ret, u8 *p0){
 u64 v1[3],v6[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__clone__d0c272a3((u8*)v6,p0);
 tl_memmove((u8*)v1,(u8*)v6,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::string::String as Eq>::eq */
u8 tl_std_alloc_string__eq__c6969b76(u8 *p0, u8 *p1){
 return tl_std_alloc_vec__eq__0afa8d2f(p0,p1);
}
/* <std::alloc::string::String>::from_str */
void tl_std_alloc_string__from_str__51524dc5(u8 *__ret, const u8 *p0){
 u64 v2=0;
 u64 v0[2],v1[3],v3[3];
 tl_memcpy(v0,p0,16u);
 v2=tl_lang_slice__len__1de54fcb((u8*)v0);
 tl_std_alloc_string__with_capacity__33d9c6e3((u8*)v3,v2);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_std_alloc_string__push_str__3eb0ebca((u8*)v1,(u8*)v0);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* <std::alloc::string::String>::from_utf8 */
void tl_std_alloc_string__from_utf8__1e65ae45(u8 *__ret, const u8 *p0){
 u32 v5=0;
 u8 *v6=0,*v10=0;
 u64 v0[3],v2[2],v3[4],v4[7],v9[3];
 tl_memcpy(v0,p0,24u);
 tl_std_alloc_vec__as_slice__0fc2f43a((u8*)v2,(u8*)v0);
 tl_std_str__validate_utf8((u8*)v3,(u8*)v2);
 v5=tl_ld_u32((u8*)v3);
 if(v5!=0u) goto L1;
 memset((u8*)v4,0,56u);
 tl_st_u32((u8*)v4,0u);
 v6=tl_ptr_add((u8*)v4,8UL);
 memset(v6,0,24u);
 tl_memmove(v6,(u8*)v0,24u);
 goto L0;
L1:;
 if(v5!=1u) goto L2;
 tl_memmove((u8*)v9,tl_ptr_add((u8*)v3,8UL),24u);
 memset((u8*)v4,0,56u);
 tl_st_u32((u8*)v4,1u);
 v10=tl_ptr_add((u8*)v4,8UL);
 memset(v10,0,48u);
 tl_memmove(v10,(u8*)v0,24u);
 tl_memmove(tl_ptr_add(v10,24UL),(u8*)v9,24u);
 goto L0;
L2:;
 tl_a64_trap(0UL);
L0:;
 tl_memcpy(__ret,(u8*)v4,56u);
 return;
}
/* <std::alloc::string::String as Hash>::hash<std::hash::FxHasher> */
void tl_std_alloc_string__hash__16fb3418(u8 *__ret, u8 *p0, const u8 *p1){
 u64 v1[1],v4[2],v5[1];
 tl_memcpy(v1,p1,8u);
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v4,p0);
 tl_std_hash__hash__fecb4500((u8*)v5,(u8*)v4,(u8*)v1);
 tl_memcpy(__ret,(u8*)v5,8u);
 return;
}
/* <std::alloc::string::String>::is_empty */
u8 tl_std_alloc_string__is_empty__f7b6570c(u8 *p0){
 u64 v3=0;
 v3=tl_compiler_driver_a64_lower__cur_word__f53132de(p0);
 return (u8)((v3)==(0UL)?1u:0u);
}
/* <std::alloc::string::String>::new */
void tl_std_alloc_string__new__ac7efe1a(u8 *__ret){
 u64 v0[3],v2[3];
 memset((u8*)v0,0,24u);
 tl_std_alloc_vec__new__3424ebb3((u8*)v2);
 tl_memmove((u8*)v0,(u8*)v2,24u);
 tl_memcpy(__ret,(u8*)v0,24u);
 return;
}
/* <std::alloc::string::String>::push */
void tl_std_alloc_string__push__8b338d2b(u8 *p0, u32 p1){
 u64 v6=0;
 u64 v2[2],v4[1],v10[2],v12[2];
 tl_std_char__encode_utf8_array__b14d662b((u8*)v2,p1);
 tl_memmove((u8*)v4,(u8*)v2,4u);
 v6=tl_ld_u64(tl_ptr_add((u8*)v2,8UL));
 tl_lang_array__as_slice__c7fb98e7((u8*)v10,(u8*)v4);
 tl_lang_slice__sub_slice__28e88e8c((u8*)v12,(u8*)v10,0UL,v6);
 tl_std_alloc_vec__extend_from_slice__76c92a68(p0,(u8*)v12);
 return;
}
/* <std::alloc::string::String>::push_str */
void tl_std_alloc_string__push_str__3eb0ebca(u8 *p0, const u8 *p1){
 u64 v1[2],v4[2];
 tl_memcpy(v1,p1,16u);
 tl_lang_str__as_bytes__21a51809((u8*)v4,(u8*)v1);
 tl_std_alloc_vec__extend_from_slice__76c92a68(p0,(u8*)v4);
 return;
}
/* <std::alloc::string::String>::with_capacity */
void tl_std_alloc_string__with_capacity__33d9c6e3(u8 *__ret, u64 p0){
 u64 v1[3],v3[3];
 memset((u8*)v1,0,24u);
 tl_std_alloc_vec__with_capacity__08689df3((u8*)v3,p0);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
