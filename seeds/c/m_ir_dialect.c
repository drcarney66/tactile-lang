/* module: ir::dialect */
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
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}
extern u64 tl_std_alloc_hashmap__len__ed86fca8(u8 *p0);
extern void tl_std_alloc_vec__new__035834f2(u8 *__ret);
extern void tl_std_alloc_vec__new__24f75f2b(u8 *__ret);
extern void tl_std_alloc_vec__push__304c0640(u8 *p0, u32 p1);
void tl_ir_dialect__empty__c1e29c37(u8 *__ret);
void tl_ir_dialect__new__1f1da28a(u8 *__ret);
u64 tl_ir_dialect__push__8002ea06(u8 *p0, u32 p1);

/* <ir::dialect::BitSet>::empty */
void tl_ir_dialect__empty__c1e29c37(u8 *__ret){
 u64 v0[3],v2[3];
 memset((u8*)v0,0,24u);
 tl_std_alloc_vec__new__035834f2((u8*)v2);
 tl_memmove((u8*)v0,(u8*)v2,24u);
 tl_memcpy(__ret,(u8*)v0,24u);
 return;
}
/* <ir::dialect::Radix<u32>>::new<u32> */
void tl_ir_dialect__new__1f1da28a(u8 *__ret){
 u64 v0[3],v2[3];
 memset((u8*)v0,0,24u);
 tl_std_alloc_vec__new__24f75f2b((u8*)v2);
 tl_memmove((u8*)v0,(u8*)v2,24u);
 tl_memcpy(__ret,(u8*)v0,24u);
 return;
}
/* <ir::dialect::Radix<u32>>::push<u32> */
u64 tl_ir_dialect__push__8002ea06(u8 *p0, u32 p1){
 u64 v2=0;
 v2=tl_std_alloc_hashmap__len__ed86fca8(p0);
 tl_std_alloc_vec__push__304c0640(p0,p1);
 return v2;
}
