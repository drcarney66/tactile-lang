/* module: lang::str */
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
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
void tl_lang_str__as_bytes__21a51809(u8 *__ret, const u8 *p0);
u8 tl_lang_str__is_empty__7cd87844(const u8 *p0);

/* <str>::as_bytes */
void tl_lang_str__as_bytes__21a51809(u8 *__ret, const u8 *p0){
 tl_memcpy(__ret, p0, 16u);
}
/* <str>::is_empty */
u8 tl_lang_str__is_empty__7cd87844(const u8 *p0){
 u64 v1=0;
 u64 v0[2];
 tl_memcpy(v0,p0,16u);
 v1=tl_lang_slice__len__1de54fcb((u8*)v0);
 return (u8)((v1)==(0UL)?1u:0u);
}
