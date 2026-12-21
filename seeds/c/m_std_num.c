/* module: std::num */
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
extern void *memset(void *, int, tl_usize);
extern void tl_a64_trap(u64);
static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static u32 tl_add_u32(u32 a,u32 b){u32 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static u32 tl_sub_u32(u32 a,u32 b){if(a<b){tl_a64_trap(5UL);}return a-b;}
static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}
static u64 tl_sub_u64(u64 a,u64 b){if(a<b){tl_a64_trap(5UL);}return a-b;}
static u64 tl_mul_u64(u64 a,u64 b){if(((a|b)>>32)!=0UL&&a!=0UL&&b>18446744073709551615UL/a){tl_a64_trap(5UL);}return a*b;}
static u64 tl_div_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a/b;}
static u64 tl_shl_u64(u64 a,u64 s){if(s>=64UL){tl_a64_trap(5UL);}return a<<(s&63UL);}
void tl_std_num__checked_add__94ff9399(u8 *__ret, u64 p0, u64 p1);
void tl_std_num__checked_mul__6953b92a(u8 *__ret, u64 p0, u64 p1);
u32 tl_std_num__leading_zeros__b059881a(u64 p0);
u64 tl_std_num__next_power_of_two__2b7a7b6a(u64 p0);
u64 tl_std_num__next_power_of_two__b8114897(u64 p0);
u32 tl_std_num__saturating_add__94d42112(u32 p0, u32 p1);
u64 tl_std_num__saturating_mul__81b0e1f9(u64 p0, u64 p1);
u64 tl_std_num__saturating_sub__179f413d(u64 p0, u64 p1);

/* <u64>::checked_add */
void tl_std_num__checked_add__94ff9399(u8 *__ret, u64 p0, u64 p1){
 u64 v4=0;
 u64 v2[2];
 v4=tl_sub_u64(18446744073709551615UL,p1);
 if((((u8)((p0)<=(v4)?1u:0u)))==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_u64(tl_ptr_add((u8*)v2,8UL),tl_add_u64(p0,p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <u64>::checked_mul */
void tl_std_num__checked_mul__6953b92a(u8 *__ret, u64 p0, u64 p1){
 u8 v3=0;
 u64 v7=0;
 u64 v2[2];
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v7=tl_div_u64(18446744073709551615UL,p1);
 v3=((u8)((p0)<=(v7)?1u:0u));
 goto L3;
L2:;
 v3=(u8)1u;
L3:;
 if((v3)==0u) goto L0;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,1u);
 tl_st_u64(tl_ptr_add((u8*)v2,8UL),tl_mul_u64(p0,p1));
 goto L1;
L0:;
 memset((u8*)v2,0,16u);
 tl_st_u32((u8*)v2,0u);
L1:;
 tl_memcpy(__ret,(u8*)v2,16u);
 return;
}
/* <u64>::leading_zeros */
u32 tl_std_num__leading_zeros__b059881a(u64 p0){
 u32 v1=0,v2=0,v7=0;
 u64 v8=0;
 v1=64u;
 v2=0u;
L0:;
 if((((u8)((v1)>(0u)?1u:0u)))==0u) goto L1;
 v7=tl_sub_u32(v1,1u);
 v8=tl_shl_u64(1UL,(u64)(v7));
 if((((u8)((p0)<(v8)?1u:0u)))==0u) goto L1;
 v2=tl_add_u32(v2,1u);
 v1=tl_sub_u32(v1,1u);
 goto L0;
L1:;
 return v2;
}
/* <usize>::next_power_of_two */
u64 tl_std_num__next_power_of_two__2b7a7b6a(u64 p0){
 u64 v2=0;
 v2=tl_std_num__next_power_of_two__b8114897(((u64)(p0)));
 return ((u64)(v2));
}
/* <u64>::next_power_of_two */
u64 tl_std_num__next_power_of_two__b8114897(u64 p0){
 u32 v4=0,v9=0;
 u64 v1=0,v8=0;
 if((((u8)((p0)<=(1UL)?1u:0u)))==0u) goto L0;
 v1=1UL;
 goto L1;
L0:;
 v8=tl_sub_u64(p0,1UL);
 v9=tl_std_num__leading_zeros__b059881a(v8);
 v4=tl_sub_u32(64u,v9);
 v1=tl_shl_u64(1UL,(u64)(v4));
L1:;
 return v1;
}
/* <u32>::saturating_add */
u32 tl_std_num__saturating_add__94d42112(u32 p0, u32 p1){
 u32 v2=0,v4=0;
 v4=tl_sub_u32(4294967295u,p1);
 if((((u8)((p0)<=(v4)?1u:0u)))==0u) goto L0;
 v2=tl_add_u32(p0,p1);
 goto L1;
L0:;
 v2=4294967295u;
L1:;
 return v2;
}
/* <u64>::saturating_mul */
u64 tl_std_num__saturating_mul__81b0e1f9(u64 p0, u64 p1){
 u8 v3=0;
 u64 v2=0,v7=0;
 if((((u8)((p1)==(0UL)?1u:0u)))!=0u) goto L2;
 v7=tl_div_u64(18446744073709551615UL,p1);
 v3=((u8)((p0)<=(v7)?1u:0u));
 goto L3;
L2:;
 v3=(u8)1u;
L3:;
 if((v3)==0u) goto L0;
 v2=tl_mul_u64(p0,p1);
 goto L1;
L0:;
 v2=18446744073709551615UL;
L1:;
 return v2;
}
/* <u64>::saturating_sub */
u64 tl_std_num__saturating_sub__179f413d(u64 p0, u64 p1){
 u64 v2=0;
 if((((u8)((p0)>=(p1)?1u:0u)))==0u) goto L0;
 v2=tl_sub_u64(p0,p1);
 goto L1;
L0:;
 v2=0UL;
L1:;
 return v2;
}
