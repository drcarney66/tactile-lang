/* module: compiler::obj::elf */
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
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}
static void tl_st_fn(u8 *p, tl_fn_ptr v){memcpy(p,&v,sizeof(tl_fn_ptr));}
static u8 tl_and_u8(u8 a,u8 b){return (u8)(a&b);}
static u8 tl_shr_u8(u8 a,u32 s){return (u8)((u32)a>>(s&7u));}
static u16 tl_shr_u16(u16 a,u32 s){return (u16)((u32)a>>(s&15u));}
static u32 tl_sub_u32(u32 a,u32 b){return a-b;}
static u32 tl_mul_u32(u32 a,u32 b){return a*b;}
static u32 tl_shr_u32(u32 a,u32 s){return a>>(s&31u);}
static u64 tl_add_u64(u64 a,u64 b){return a+b;}
static u64 tl_sub_u64(u64 a,u64 b){return a-b;}
static u64 tl_div_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a/b;}
static u64 tl_rem_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a%b;}
static u64 tl_and_u64(u64 a,u64 b){return a&b;}
static u64 tl_shr_u64(u64 a,u32 s){return a>>(s&63u);}
static u64 tl_bnot_u64(u64 a){return ~a;}
extern const u8 tl_r_a284110aa62d[],tl_r_c834830328e1[],tl_r_d48573e75a65[];
extern u64 tl_door_types__raw__8b5f9633(const u8 *p0);
extern void tl_lang_array__as_slice__62db63f6(u8 *__ret, u8 *p0);
extern u32 tl_lang_int__narrow__01afc019(u64 p0);
extern u64 tl_lang_int__narrow__8ac038cd(u64 p0);
extern u8 tl_lang_int__truncate__cfd7a7ac(u16 p0);
extern u8 tl_lang_int__truncate__d4560a68(u32 p0);
extern u8 * tl_lang_ptr__cast__0035124f(u8 *p0);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
extern u64 tl_std_alloc_hashmap__len__ed86fca8(u8 *p0);
extern void tl_std_alloc_string__as_str__cd2c67dd(u8 *__ret, u8 *p0);
extern void tl_std_alloc_string__clone__1e728388(u8 *__ret, u8 *p0);
extern void tl_std_alloc_string__from_str__51524dc5(u8 *__ret, const u8 *p0);
extern void tl_std_alloc_string__from_utf8__1e65ae45(u8 *__ret, const u8 *p0);
extern void tl_std_alloc_string__push_str__3eb0ebca(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__extend_from_slice__76c92a68(u8 *p0, const u8 *p1);
extern void tl_std_alloc_vec__new__3424ebb3(u8 *__ret);
extern void tl_std_alloc_vec__push__69816026(u8 *p0, u8 p1);
extern void tl_std_alloc_vec__update__17600f7c(u8 *p0, u64 p1, const u8 *p2);
extern void tl_std_alloc_vec__with_capacity__08689df3(u8 *__ret, u64 p0);
extern void tl_std_num__checked_add__94ff9399(u8 *__ret, u64 p0, u64 p1);
u8 tl_compiler_obj_elf__a64_ldr_scale_at(const u8 *p0, u64 p1);
void tl_compiler_obj_elf__a64_reloc_to_tcb(u8 *__ret, const u8 *p0, u8 p1);
void tl_compiler_obj_elf__align_up_u64_checked(u8 *__ret, u64 p0, u64 p1);
void tl_compiler_obj_elf__derive_clone__49a9880b(u8 *__ret, u8 *p0);
void tl_compiler_obj_elf__encode_debug_sites(u8 *__ret, const u8 *p0);
void tl_compiler_obj_elf__ext_sym_name(u8 *__ret, const u8 *p0);
void tl_compiler_obj_elf__fun_sym_name(u8 *__ret, const u8 *p0);
u8 tl_compiler_obj_elf__is_pow2_u64(u64 p0);
void tl_compiler_obj_elf__pad_a64_nops_16(u8 *p0);
void tl_compiler_obj_elf__pad_zeros_to_len(u8 *__ret, u8 *p0, u64 p1);
void tl_compiler_obj_elf__push_hex_u64(u8 *p0, u64 p1);
void tl_compiler_obj_elf__push_u16_le(u8 *p0, u16 p1);
void tl_compiler_obj_elf__push_u32_le(u8 *p0, u32 p1);
void tl_compiler_obj_elf__push_u64_le(u8 *p0, u64 p1);
void tl_compiler_obj_elf__write_u32_le_at(u8 *p0, u64 p1, u32 p2);
static void tl_compiler_obj_elf__write_u32_le_at__cl0(u8 *p0, u8 *p1);
static void tl_compiler_obj_elf__write_u32_le_at__cl1(u8 *p0, u8 *p1);
static void tl_compiler_obj_elf__write_u32_le_at__cl2(u8 *p0, u8 *p1);
static void tl_compiler_obj_elf__write_u32_le_at__cl3(u8 *p0, u8 *p1);
void tl_compiler_obj_elf__write_u64_le_at(u8 *p0, u64 p1, u64 p2);

/* compiler::obj::elf::a64_ldr_scale_at */
u8 tl_compiler_obj_elf__a64_ldr_scale_at(const u8 *p0, u64 p1){
 u8 v7=0;
 u8 *v4=0;
 u64 v0[2];
 tl_memcpy(v0,p0,16u);
 v4=tl_ld_ptr((u8*)v0);
 v7=tl_shr_u8(tl_ld_u8(tl_ptr_add(v4,(u64)(tl_add_u64(p1,3UL))*1UL)),(u32)(6u));
 return tl_and_u8(v7,((u8)3u));
}
/* compiler::obj::elf::a64_reloc_to_tcb */
void tl_compiler_obj_elf__a64_reloc_to_tcb(u8 *__ret, const u8 *p0, u8 p1){
 u32 v3=0;
 u8 *v4=0,*v5=0,*v6=0,*v9=0,*v11=0,*v12=0;
 u64 v0[1],v2[3];
 tl_memcpy(v0,p0,4u);
 v3=tl_ld_u32((u8*)v0);
 if(tl_ld_u32((u8*)v0)!=0u) goto L3;
 goto L2;
L3:;
 if(tl_ld_u32((u8*)v0)!=1u) goto L4;
 goto L2;
L4:;
 goto L1;
L2:;
 memset((u8*)v2,0,24u);
 tl_st_u32((u8*)v2,0u);
 v4=tl_ptr_add((u8*)v2,8UL);
 memset(v4,0,8u);
 tl_st_u32(v4,0u);
 goto L0;
L1:;
 if(v3!=2u) goto L5;
 memset((u8*)v2,0,24u);
 tl_st_u32((u8*)v2,0u);
 v5=tl_ptr_add((u8*)v2,8UL);
 memset(v5,0,8u);
 tl_st_u32(v5,1u);
 goto L0;
L5:;
 if(v3!=3u) goto L6;
 memset((u8*)v2,0,24u);
 tl_st_u32((u8*)v2,0u);
 v6=tl_ptr_add((u8*)v2,8UL);
 memset(v6,0,8u);
 tl_st_u32(v6,2u);
 goto L0;
L6:;
 if(v3!=4u) goto L7;
 if((((u8)((p1)<=(((u8)3u))?1u:0u)))==0u) goto L8;
 memset((u8*)v2,0,24u);
 tl_st_u32((u8*)v2,0u);
 v9=tl_ptr_add((u8*)v2,8UL);
 memset(v9,0,8u);
 tl_st_u32(v9,3u);
 tl_st_u8(tl_ptr_add(v9,4UL),p1);
 goto L9;
L8:;
 memset((u8*)v2,0,24u);
 tl_st_u32((u8*)v2,1u);
 v11=tl_ptr_add((u8*)v2,8UL);
 memset(v11,0,16u);
 tl_st_u32(v11,3u);
L9:;
 goto L0;
L7:;
 if(v3!=5u) goto L10;
 memset((u8*)v2,0,24u);
 tl_st_u32((u8*)v2,0u);
 v12=tl_ptr_add((u8*)v2,8UL);
 memset(v12,0,8u);
 tl_st_u32(v12,6u);
 goto L0;
L10:;
L0:;
 tl_memcpy(__ret,(u8*)v2,24u);
 return;
}
/* compiler::obj::elf::align_up_u64_checked */
void tl_compiler_obj_elf__align_up_u64_checked(u8 *__ret, u64 p0, u64 p1){
 u8 v2=0;
 u32 v12=0;
 u64 v9=0,v14=0;
 u8 *v5=0,*v17=0;
 u64 v4[3],v10[2],v11[3];
 v2=tl_compiler_obj_elf__is_pow2_u64(p1);
 if((((u8)((v2)==0u?1u:0u)))==0u) goto L0;
 memset((u8*)v4,0,24u);
 tl_st_u32((u8*)v4,1u);
 v5=tl_ptr_add((u8*)v4,8UL);
 memset(v5,0,16u);
 tl_st_u32(v5,1u);
 tl_st_u64(tl_ptr_add(v5,8UL),p1);
 tl_memcpy(__ret,(u8*)v4,24u);
 return;
L0:;
 v9=tl_sub_u64(p1,1UL);
 tl_std_num__checked_add__94ff9399((u8*)v10,p0,v9);
 v12=tl_ld_u32((u8*)v10);
 if(v12!=1u) goto L3;
 v14=tl_ld_u64(tl_ptr_add((u8*)v10,8UL));
 memset((u8*)v11,0,24u);
 tl_st_u32((u8*)v11,0u);
 tl_st_u64(tl_ptr_add((u8*)v11,8UL),tl_and_u64(v14,tl_bnot_u64(v9)));
 goto L2;
L3:;
 if(v12!=0u) goto L4;
 memset((u8*)v11,0,24u);
 tl_st_u32((u8*)v11,1u);
 v17=tl_ptr_add((u8*)v11,8UL);
 memset(v17,0,16u);
 tl_st_u32(v17,2u);
 goto L2;
L4:;
L2:;
 tl_memcpy(__ret,(u8*)v11,24u);
 return;
}
/* <compiler::obj::elf::ObjSymbol as Clone>::clone */
void tl_compiler_obj_elf__derive_clone__49a9880b(u8 *__ret, u8 *p0){
 tl_memcpy(__ret, p0, 104u);
 tl_std_alloc_string__clone__1e728388(tl_ptr_add(__ret, 8UL), tl_ptr_add(p0, 8UL));
}
/* compiler::obj::elf::encode_debug_sites */
void tl_compiler_obj_elf__encode_debug_sites(u8 *__ret, const u8 *p0){
 u32 v15=0;
 u64 v14=0,v17=0,v18=0,v19=0,v26=0;
 u8 *v21=0,*v36=0;
 u64 v0[2],v1[3],v2[3],v23[8],v37[2];
 tl_memcpy(v0,p0,16u);
 tl_std_alloc_vec__new__3424ebb3((u8*)v2);
 tl_memmove((u8*)v1,(u8*)v2,24u);
 tl_std_alloc_vec__push__69816026((u8*)v1,((u8)84u));
 tl_std_alloc_vec__push__69816026((u8*)v1,((u8)76u));
 tl_std_alloc_vec__push__69816026((u8*)v1,((u8)83u));
 tl_std_alloc_vec__push__69816026((u8*)v1,((u8)84u));
 tl_compiler_obj_elf__push_u32_le((u8*)v1,1u);
 v14=tl_lang_slice__len__1de54fcb((u8*)v0);
 v15=tl_lang_int__narrow__01afc019(v14);
 tl_compiler_obj_elf__push_u32_le((u8*)v1,v15);
 v17=tl_lang_slice__len__1de54fcb((u8*)v0);
 v18=0UL;
 v19=v17;
L0:;
 if((v18)>=(v19)) goto L2;
 v21=tl_ld_ptr((u8*)v0);
 tl_memmove((u8*)v23,tl_ptr_add(v21,(u64)(v18)*64UL),64u);
 v26=tl_door_types__raw__8b5f9633((u8*)v23);
 tl_compiler_obj_elf__push_u64_le((u8*)v1,v26);
 tl_compiler_obj_elf__push_u32_le((u8*)v1,tl_ld_u32(tl_ptr_add((u8*)v23,8UL)));
 tl_compiler_obj_elf__push_u32_le((u8*)v1,tl_ld_u32(tl_ptr_add((u8*)v23,12UL)));
 v36=tl_lang_ptr__cast__0035124f(tl_ptr_add((u8*)v23,16UL));
 tl_lang_array__as_slice__62db63f6((u8*)v37,v36);
 tl_std_alloc_vec__extend_from_slice__76c92a68((u8*)v1,(u8*)v37);
 tl_compiler_obj_elf__push_u32_le((u8*)v1,tl_ld_u32(tl_ptr_add(tl_ptr_add((u8*)v23,16UL),32UL)));
 tl_compiler_obj_elf__push_u32_le((u8*)v1,tl_ld_u32(tl_ptr_add(tl_ptr_add((u8*)v23,16UL),36UL)));
 tl_compiler_obj_elf__push_u32_le((u8*)v1,tl_ld_u32(tl_ptr_add(tl_ptr_add((u8*)v23,16UL),40UL)));
 v18=tl_add_u64(v18,1UL);
 goto L0;
L2:;
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* compiler::obj::elf::ext_sym_name */
void tl_compiler_obj_elf__ext_sym_name(u8 *__ret, const u8 *p0){
 u64 v5=0;
 u64 v0[1],v1[3],v2[2],v3[3];
 tl_memcpy(v0,p0,8u);
 tl_st_ptr((u8*)v2,(u8*)(tl_usize)tl_r_d48573e75a65);
 tl_st_u64((u8*)v2+8,4UL);
 tl_std_alloc_string__from_str__51524dc5((u8*)v3,(u8*)v2);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 v5=tl_door_types__raw__8b5f9633((u8*)v0);
 tl_compiler_obj_elf__push_hex_u64((u8*)v1,v5);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* compiler::obj::elf::fun_sym_name */
void tl_compiler_obj_elf__fun_sym_name(u8 *__ret, const u8 *p0){
 u64 v5=0;
 u64 v0[1],v1[3],v2[2],v3[3];
 tl_memcpy(v0,p0,8u);
 tl_st_ptr((u8*)v2,(u8*)(tl_usize)tl_r_c834830328e1);
 tl_st_u64((u8*)v2+8,3UL);
 tl_std_alloc_string__from_str__51524dc5((u8*)v3,(u8*)v2);
 tl_memmove((u8*)v1,(u8*)v3,24u);
 v5=tl_door_types__raw__8b5f9633((u8*)v0);
 tl_compiler_obj_elf__push_hex_u64((u8*)v1,v5);
 tl_memcpy(__ret,(u8*)v1,24u);
 return;
}
/* compiler::obj::elf::is_pow2_u64 */
u8 tl_compiler_obj_elf__is_pow2_u64(u64 p0){
 u8 v1=0;
 if((((u8)((p0)>(0UL)?1u:0u)))==0u) goto L0;
 v1=((u8)((tl_and_u64(p0,tl_sub_u64(p0,1UL)))==(0UL)?1u:0u));
 goto L1;
L0:;
 v1=(u8)0u;
L1:;
 return v1;
}
/* compiler::obj::elf::pad_a64_nops_16 */
void tl_compiler_obj_elf__pad_a64_nops_16(u8 *p0){
 u64 v3=0,v6=0,v11=0,v14=0,v16=0,v17=0,v21=0,v23=0,v24=0;
 v3=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v6=tl_rem_u64(v3,16UL);
 if((((u8)((v6)!=(0UL)?1u:0u)))==0u) goto L0;
 v11=tl_sub_u64(16UL,v6);
 v14=tl_div_u64(v11,4UL);
 v16=0UL;
 v17=v14;
L2:;
 if((v16)>=(v17)) goto L4;
 tl_compiler_obj_elf__push_u32_le(p0,3573751839u);
 v16=tl_add_u64(v16,1UL);
 goto L2;
L4:;
 v21=tl_rem_u64(v11,4UL);
 v23=0UL;
 v24=v21;
L5:;
 if((v23)>=(v24)) goto L7;
 tl_std_alloc_vec__push__69816026(p0,((u8)0u));
 v23=tl_add_u64(v23,1UL);
 goto L5;
L7:;
 goto L1;
L0:;
L1:;
 return;
}
/* compiler::obj::elf::pad_zeros_to_len */
void tl_compiler_obj_elf__pad_zeros_to_len(u8 *__ret, u8 *p0, u64 p1){
 u64 v4=0,v6=0,v12=0,v20=0,v22=0,v23=0;
 u64 v8[2],v9[3],v16[2],v17[3],v27[1];
 v4=tl_std_alloc_hashmap__len__ed86fca8(p0);
 v6=((u64)(v4));
 if((((u8)((p1)<(v6)?1u:0u)))==0u) goto L0;
 memset((u8*)v8,0,16u);
 tl_st_u32((u8*)v8,7u);
 memset((u8*)v9,0,24u);
 tl_st_u32((u8*)v9,1u);
 tl_memmove(tl_ptr_add((u8*)v9,8UL),(u8*)v8,16u);
 tl_memcpy(__ret,(u8*)v9,24u);
 return;
L0:;
 v12=tl_sub_u64(p1,v6);
 if((((u8)((v12)>(((u64)(18446744073709551615UL)))?1u:0u)))==0u) goto L2;
 memset((u8*)v16,0,16u);
 tl_st_u32((u8*)v16,2u);
 memset((u8*)v17,0,24u);
 tl_st_u32((u8*)v17,1u);
 tl_memmove(tl_ptr_add((u8*)v17,8UL),(u8*)v16,16u);
 tl_memcpy(__ret,(u8*)v17,24u);
 return;
L2:;
 v20=tl_lang_int__narrow__8ac038cd(v12);
 v22=0UL;
 v23=v20;
L4:;
 if((v22)>=(v23)) goto L6;
 tl_std_alloc_vec__push__69816026(p0,((u8)0u));
 v22=tl_add_u64(v22,1UL);
 goto L4;
L6:;
 memset((u8*)v27,0,4u);
 tl_st_u32((u8*)v27,0u);
 tl_memcpy(__ret,(u8*)v27,24u);
 return;
}
/* compiler::obj::elf::push_hex_u64 */
void tl_compiler_obj_elf__push_hex_u64(u8 *p0, u64 p1){
 u32 v14=0,v26=0;
 u64 v9=0,v10=0,v21=0;
 u8 *v22=0;
 u64 v2[2],v3[2],v4[3],v6[3],v25[7],v28[3],v30[2];
 tl_st_ptr((u8*)v2,(u8*)(tl_usize)tl_r_a284110aa62d);
 tl_st_u64((u8*)v2+8,16UL);
 tl_memmove((u8*)v3,(u8*)v2,16u);
 tl_std_alloc_vec__with_capacity__08689df3((u8*)v6,16UL);
 tl_memmove((u8*)v4,(u8*)v6,24u);
 v9=0UL;
 v10=16UL;
L0:;
 if((v9)>=(v10)) goto L2;
 v14=tl_lang_int__narrow__01afc019(v9);
 v21=tl_lang_int__narrow__8ac038cd(tl_and_u64(tl_shr_u64(p1,(u32)(tl_mul_u32(tl_sub_u32(15u,v14),4u))),15UL));
 v22=tl_ld_ptr((u8*)v3);
 tl_std_alloc_vec__push__69816026((u8*)v4,tl_ld_u8(tl_ptr_add(v22,(u64)(v21)*1UL)));
 v9=tl_add_u64(v9,1UL);
 goto L0;
L2:;
 tl_std_alloc_string__from_utf8__1e65ae45((u8*)v25,(u8*)v4);
 v26=tl_ld_u32((u8*)v25);
 if(v26!=0u) goto L4;
 tl_memmove((u8*)v28,tl_ptr_add((u8*)v25,8UL),24u);
 tl_std_alloc_string__as_str__cd2c67dd((u8*)v30,(u8*)v28);
 tl_std_alloc_string__push_str__3eb0ebca(p0,(u8*)v30);
 goto L3;
L4:;
 if(v26!=1u) goto L5;
 (void)(tl_ptr_add((u8*)v25,8UL));
 goto L3;
L5:;
L3:;
 return;
}
/* compiler::obj::elf::push_u16_le */
void tl_compiler_obj_elf__push_u16_le(u8 *p0, u16 p1){
 u8 v2=0,v7=0;
 v2=tl_lang_int__truncate__cfd7a7ac(p1);
 tl_std_alloc_vec__push__69816026(p0,v2);
 v7=tl_lang_int__truncate__cfd7a7ac(tl_shr_u16(p1,(u32)(8u)));
 tl_std_alloc_vec__push__69816026(p0,v7);
 return;
}
/* compiler::obj::elf::push_u32_le */
void tl_compiler_obj_elf__push_u32_le(u8 *p0, u32 p1){
 u8 v2=0,v7=0,v12=0,v17=0;
 v2=tl_lang_int__truncate__d4560a68(p1);
 tl_std_alloc_vec__push__69816026(p0,v2);
 v7=tl_lang_int__truncate__d4560a68(tl_shr_u32(p1,(u32)(8u)));
 tl_std_alloc_vec__push__69816026(p0,v7);
 v12=tl_lang_int__truncate__d4560a68(tl_shr_u32(p1,(u32)(16u)));
 tl_std_alloc_vec__push__69816026(p0,v12);
 v17=tl_lang_int__truncate__d4560a68(tl_shr_u32(p1,(u32)(24u)));
 tl_std_alloc_vec__push__69816026(p0,v17);
 return;
}
/* compiler::obj::elf::push_u64_le */
void tl_compiler_obj_elf__push_u64_le(u8 *p0, u64 p1){
 u32 v2=0,v5=0;
 v2=tl_lang_int__narrow__01afc019(p1);
 tl_compiler_obj_elf__push_u32_le(p0,v2);
 v5=tl_lang_int__narrow__01afc019(tl_shr_u64(p1,(u32)(32u)));
 tl_compiler_obj_elf__push_u32_le(p0,v5);
 return;
}
/* compiler::obj::elf::write_u32_le_at */
void tl_compiler_obj_elf__write_u32_le_at(u8 *p0, u64 p1, u32 p2){
 u32 v2=0;
 u64 v3[1],v4[2],v9[1],v10[2],v15[1],v16[2],v21[1],v22[2];
 v2=p2;
 tl_st_ptr(tl_ptr_add((u8*)v3,0UL),(u8*)&v2);
 tl_st_fn((u8*)v4,(tl_fn_ptr)tl_compiler_obj_elf__write_u32_le_at__cl0);
 tl_st_ptr((u8*)v4+8,(u8*)v3);
 tl_std_alloc_vec__update__17600f7c(p0,p1,(u8*)v4);
 tl_st_ptr(tl_ptr_add((u8*)v9,0UL),(u8*)&v2);
 tl_st_fn((u8*)v10,(tl_fn_ptr)tl_compiler_obj_elf__write_u32_le_at__cl1);
 tl_st_ptr((u8*)v10+8,(u8*)v9);
 tl_std_alloc_vec__update__17600f7c(p0,tl_add_u64(p1,1UL),(u8*)v10);
 tl_st_ptr(tl_ptr_add((u8*)v15,0UL),(u8*)&v2);
 tl_st_fn((u8*)v16,(tl_fn_ptr)tl_compiler_obj_elf__write_u32_le_at__cl2);
 tl_st_ptr((u8*)v16+8,(u8*)v15);
 tl_std_alloc_vec__update__17600f7c(p0,tl_add_u64(p1,2UL),(u8*)v16);
 tl_st_ptr(tl_ptr_add((u8*)v21,0UL),(u8*)&v2);
 tl_st_fn((u8*)v22,(tl_fn_ptr)tl_compiler_obj_elf__write_u32_le_at__cl3);
 tl_st_ptr((u8*)v22+8,(u8*)v21);
 tl_std_alloc_vec__update__17600f7c(p0,tl_add_u64(p1,3UL),(u8*)v22);
 return;
}
/* tl_compiler_obj_elf__write_u32_le_at__cl0 */
static void tl_compiler_obj_elf__write_u32_le_at__cl0(u8 *p0, u8 *p1){
 u8 v5=0;
 u8 *v0=0,*v4=0;
 v0=tl_ld_ptr(tl_ptr_add(p0,0UL));
 v4=p1;
 v5=tl_lang_int__truncate__d4560a68(tl_ld_u32(v0));
 if(tl_a64_fail_is_active()) goto L0;
 tl_st_u8(v4,v5);
 return;
L0:;
 return;
}
/* tl_compiler_obj_elf__write_u32_le_at__cl1 */
static void tl_compiler_obj_elf__write_u32_le_at__cl1(u8 *p0, u8 *p1){
 u8 v7=0;
 u32 v6=0;
 u8 *v0=0,*v4=0;
 v0=tl_ld_ptr(tl_ptr_add(p0,0UL));
 v4=p1;
 v6=tl_shr_u32(tl_ld_u32(v0),(u32)(8u));
 v7=tl_lang_int__truncate__d4560a68(v6);
 if(tl_a64_fail_is_active()) goto L0;
 tl_st_u8(v4,v7);
 return;
L0:;
 return;
}
/* tl_compiler_obj_elf__write_u32_le_at__cl2 */
static void tl_compiler_obj_elf__write_u32_le_at__cl2(u8 *p0, u8 *p1){
 u8 v7=0;
 u32 v6=0;
 u8 *v0=0,*v4=0;
 v0=tl_ld_ptr(tl_ptr_add(p0,0UL));
 v4=p1;
 v6=tl_shr_u32(tl_ld_u32(v0),(u32)(16u));
 v7=tl_lang_int__truncate__d4560a68(v6);
 if(tl_a64_fail_is_active()) goto L0;
 tl_st_u8(v4,v7);
 return;
L0:;
 return;
}
/* tl_compiler_obj_elf__write_u32_le_at__cl3 */
static void tl_compiler_obj_elf__write_u32_le_at__cl3(u8 *p0, u8 *p1){
 u8 v7=0;
 u32 v6=0;
 u8 *v0=0,*v4=0;
 v0=tl_ld_ptr(tl_ptr_add(p0,0UL));
 v4=p1;
 v6=tl_shr_u32(tl_ld_u32(v0),(u32)(24u));
 v7=tl_lang_int__truncate__d4560a68(v6);
 if(tl_a64_fail_is_active()) goto L0;
 tl_st_u8(v4,v7);
 return;
L0:;
 return;
}
/* compiler::obj::elf::write_u64_le_at */
void tl_compiler_obj_elf__write_u64_le_at(u8 *p0, u64 p1, u64 p2){
 u32 v3=0,v8=0;
 v3=tl_lang_int__narrow__01afc019(p2);
 tl_compiler_obj_elf__write_u32_le_at(p0,p1,v3);
 v8=tl_lang_int__narrow__01afc019(tl_shr_u64(p2,(u32)(32u)));
 tl_compiler_obj_elf__write_u32_le_at(p0,tl_add_u64(p1,4UL),v8);
 return;
}
