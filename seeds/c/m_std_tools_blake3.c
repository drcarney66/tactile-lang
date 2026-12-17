/* module: std::tools::blake3 */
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
static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}
static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}
static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}
static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}
static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}
static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}
static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}
static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}
static u8 tl_add_u8(u8 a,u8 b){return (u8)((u32)a+(u32)b);}
static u8 tl_sub_u8(u8 a,u8 b){return (u8)((u32)a-(u32)b);}
static u32 tl_sub_u32(u32 a,u32 b){return a-b;}
static u32 tl_or_u32(u32 a,u32 b){return a|b;}
static u32 tl_xor_u32(u32 a,u32 b){return a^b;}
static u32 tl_shl_u32(u32 a,u32 s){return a<<(s&31u);}
static u32 tl_shr_u32(u32 a,u32 s){return a>>(s&31u);}
static u64 tl_add_u64(u64 a,u64 b){return a+b;}
static u64 tl_sub_u64(u64 a,u64 b){return a-b;}
static u64 tl_mul_u64(u64 a,u64 b){return a*b;}
static u64 tl_and_u64(u64 a,u64 b){return a&b;}
static u64 tl_shr_u64(u64 a,u32 s){return a>>(s&63u);}
extern const u8 tl_r_c36347e7db0f[];
extern void tl_lang_array__copy__4f96dbbf(u8 *__ret, u8 *p0);
extern void tl_lang_array__copy__e9278443(u8 *__ret, u8 *p0);
extern void tl_lang_array__splat__1b5ea423(u8 *__ret, const u8 *p0);
extern void tl_lang_array__splat__3226d9f9(u8 *__ret, u8 p0);
extern void tl_lang_array__splat__d1b2f9e6(u8 *__ret, u32 p0);
extern u32 tl_lang_int__narrow__01afc019(u64 p0);
extern u8 tl_lang_int__narrow__fbd584d7(u64 p0);
extern u8 tl_lang_int__truncate__d4560a68(u32 p0);
extern u64 tl_lang_int__wrapping_add__983b1408(u64 p0, u64 p1);
extern u32 tl_lang_int__wrapping_add__cabc8150(u32 p0, u32 p1);
extern u64 tl_lang_slice__len__1de54fcb(const u8 *p0);
void tl_std_tools_blake3__add_chunk_chaining_value__93f8f5b7(u8 *p0, const u8 *p1, u64 p2);
void tl_std_tools_blake3__chunk_output__37e593ae(u8 *__ret, u8 *p0);
u32 tl_std_tools_blake3__chunk_start_flag__08665d06(u8 *p0);
void tl_std_tools_blake3__compress(u8 *__ret, u8 *p0, u8 *p1, u64 p2, u32 p3, u32 p4);
void tl_std_tools_blake3__copy__2e478711(u8 *__ret, u8 *p0);
void tl_std_tools_blake3__finalize__00135f4d(u8 *__ret, u8 *p0);
void tl_std_tools_blake3__first8(u8 *__ret, u8 *p0);
void tl_std_tools_blake3__hash(u8 *__ret, const u8 *p0);
u32 tl_std_tools_blake3__le_u32(u8 p0, u8 p1, u8 p2, u8 p3);
void tl_std_tools_blake3__new__05359103(u8 *__ret);
void tl_std_tools_blake3__output_chaining_value(u8 *__ret, u8 *p0);
void tl_std_tools_blake3__parent_cv(u8 *__ret, u8 *p0, u8 *p1, u8 *p2, u32 p3);
void tl_std_tools_blake3__parent_output(u8 *__ret, u8 *p0, u8 *p1, u8 *p2, u32 p3);
void tl_std_tools_blake3__permute_msg(u8 *__ret, u8 *p0);
void tl_std_tools_blake3__quarter_round(u8 *__ret, u32 p0, u32 p1, u32 p2, u32 p3, u32 p4, u32 p5);
void tl_std_tools_blake3__root_output__9082eb7f(u8 *__ret, u8 *p0);
u32 tl_std_tools_blake3__rotr32(u32 p0, u32 p1);
void tl_std_tools_blake3__round(u8 *p0, u8 *p1);
void tl_std_tools_blake3__update__4ce29084(u8 *p0, const u8 *p1);
void tl_std_tools_blake3__words8_to_bytes(u8 *__ret, u8 *p0);
void tl_std_tools_blake3__words_from_le_block(u8 *__ret, u8 *p0);

/* <std::tools::blake3::Hasher>::add_chunk_chaining_value */
void tl_std_tools_blake3__add_chunk_chaining_value__93f8f5b7(u8 *p0, const u8 *p1, u64 p2){
 u64 v2=0,v18=0,v40=0;
 u8 *v12=0,*v44=0;
 u64 v1[4],v21[4],v29[4];
 tl_memcpy(v1,p1,32u);
 v2=p2;
L0:;
 if((((u8)((tl_and_u64(v2,1UL))==(0UL)?1u:0u)))==0u) goto L1;
 if((((u8)((tl_ld_u8(tl_ptr_add(p0,1872UL)))>(((u8)0u))?1u:0u)))==0u) goto L1;
 v12=tl_ptr_add(p0,1872UL);
 tl_st_u8(v12,tl_sub_u8(tl_ld_u8(v12),((u8)1u)));
 v18=((u64)(tl_ld_u8(tl_ptr_add(p0,1872UL))));
 tl_memmove((u8*)v21,tl_ptr_add(tl_ptr_add(p0,144UL),(u64)(v18)*32UL),32u);
 tl_std_tools_blake3__parent_cv((u8*)v29,(u8*)v21,(u8*)v1,tl_ptr_add(p0,112UL),tl_ld_u32(tl_ptr_add(p0,108UL)));
 tl_memmove((u8*)v1,(u8*)v29,32u);
 v2=tl_shr_u64(v2,(u32)(1u));
 goto L0;
L1:;
 if((((u8)((tl_ld_u8(tl_ptr_add(p0,1872UL)))<(((u8)54u))?1u:0u)))==0u) goto L2;
 v40=((u64)(tl_ld_u8(tl_ptr_add(p0,1872UL))));
 tl_memmove(tl_ptr_add(tl_ptr_add(p0,144UL),(u64)(v40)*32UL),(u8*)v1,32u);
 v44=tl_ptr_add(p0,1872UL);
 tl_st_u8(v44,tl_add_u8(tl_ld_u8(v44),((u8)1u)));
 goto L3;
L2:;
L3:;
 return;
}
/* <std::tools::blake3::Hasher>::chunk_output */
void tl_std_tools_blake3__chunk_output__37e593ae(u8 *__ret, u8 *p0){
 u32 v37=0,v38=0;
 u64 v4=0,v8=0,v9=0,v10=0;
 u64 v1[8],v3[8],v17[14],v22[4],v25[8];
 tl_lang_array__splat__3226d9f9((u8*)v3,((u8)0u));
 tl_memmove((u8*)v1,(u8*)v3,64u);
 v4=((u64)(tl_ld_u8(tl_ptr_add(p0,104UL))));
 v8=0UL;
 v9=v4;
L0:;
 if((v8)>=(v9)) goto L2;
 v10=v8;
 tl_memmove(tl_ptr_add((u8*)v1,(u64)(v10)*1UL),tl_ptr_add(tl_ptr_add(p0,40UL),(u64)(v10)*1UL),1u);
 v8=tl_add_u64(v8,1UL);
 goto L0;
L2:;
 memset((u8*)v17,0,112u);
 tl_lang_array__copy__4f96dbbf((u8*)v22,p0);
 tl_memmove((u8*)v17,(u8*)v22,32u);
 tl_std_tools_blake3__words_from_le_block((u8*)v25,(u8*)v1);
 tl_memmove(tl_ptr_add((u8*)v17,32UL),(u8*)v25,64u);
 tl_memmove(tl_ptr_add((u8*)v17,96UL),tl_ptr_add(p0,32UL),8u);
 tl_st_u32(tl_ptr_add((u8*)v17,104UL),(u32)(((u64)(tl_ld_u8(tl_ptr_add(p0,104UL))))));
 v37=tl_std_tools_blake3__chunk_start_flag__08665d06(p0);
 v38=tl_or_u32(tl_ld_u32(tl_ptr_add(p0,108UL)),v37);
 tl_st_u32(tl_ptr_add((u8*)v17,108UL),tl_or_u32(v38,2u));
 tl_memcpy(__ret,(u8*)v17,112u);
 return;
}
/* <std::tools::blake3::Hasher>::chunk_start_flag */
u32 tl_std_tools_blake3__chunk_start_flag__08665d06(u8 *p0){
 u32 v1=0;
 if((((u8)((tl_ld_u8(tl_ptr_add(p0,105UL)))==(((u8)0u))?1u:0u)))==0u) goto L0;
 v1=1u;
 goto L1;
L0:;
 v1=0u;
L1:;
 return v1;
}
/* std::tools::blake3::compress */
void tl_std_tools_blake3__compress(u8 *__ret, u8 *p0, u8 *p1, u64 p2, u32 p3, u32 p4){
 u32 v42=0,v45=0,v98=0,v105=0,v112=0,v119=0,v126=0,v133=0,v140=0,v147=0,v155=0,v163=0,v171=0,v179=0,v187=0,v195=0;
 u32 v203=0,v211=0;
 u8 *v9=0,*v13=0,*v17=0,*v21=0,*v25=0,*v29=0,*v33=0,*v37=0;
 u64 v5[8],v62[8],v65[8],v69[8],v73[8],v77[8],v81[8],v85[8],v89[8],v212[8];
 v9=tl_ptr_add(p0,(u64)(0UL)*4UL);
 v13=tl_ptr_add(p0,(u64)(1UL)*4UL);
 v17=tl_ptr_add(p0,(u64)(2UL)*4UL);
 v21=tl_ptr_add(p0,(u64)(3UL)*4UL);
 v25=tl_ptr_add(p0,(u64)(4UL)*4UL);
 v29=tl_ptr_add(p0,(u64)(5UL)*4UL);
 v33=tl_ptr_add(p0,(u64)(6UL)*4UL);
 v37=tl_ptr_add(p0,(u64)(7UL)*4UL);
 v42=tl_lang_int__narrow__01afc019(p2);
 v45=tl_lang_int__narrow__01afc019(tl_shr_u64(p2,(u32)(32u)));
 tl_memmove((u8*)v5,v9,4u);
 tl_memmove(tl_ptr_add((u8*)v5,4UL),v13,4u);
 tl_memmove(tl_ptr_add((u8*)v5,8UL),v17,4u);
 tl_memmove(tl_ptr_add((u8*)v5,12UL),v21,4u);
 tl_memmove(tl_ptr_add((u8*)v5,16UL),v25,4u);
 tl_memmove(tl_ptr_add((u8*)v5,20UL),v29,4u);
 tl_memmove(tl_ptr_add((u8*)v5,24UL),v33,4u);
 tl_memmove(tl_ptr_add((u8*)v5,28UL),v37,4u);
 tl_st_u32(tl_ptr_add((u8*)v5,32UL),1779033703u);
 tl_st_u32(tl_ptr_add((u8*)v5,36UL),3144134277u);
 tl_st_u32(tl_ptr_add((u8*)v5,40UL),1013904242u);
 tl_st_u32(tl_ptr_add((u8*)v5,44UL),2773480762u);
 tl_st_u32(tl_ptr_add((u8*)v5,48UL),v42);
 tl_st_u32(tl_ptr_add((u8*)v5,52UL),v45);
 tl_st_u32(tl_ptr_add((u8*)v5,56UL),p3);
 tl_st_u32(tl_ptr_add((u8*)v5,60UL),p4);
 tl_lang_array__copy__e9278443((u8*)v65,p1);
 tl_memmove((u8*)v62,(u8*)v65,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 tl_std_tools_blake3__permute_msg((u8*)v69,(u8*)v62);
 tl_memmove((u8*)v62,(u8*)v69,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 tl_std_tools_blake3__permute_msg((u8*)v73,(u8*)v62);
 tl_memmove((u8*)v62,(u8*)v73,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 tl_std_tools_blake3__permute_msg((u8*)v77,(u8*)v62);
 tl_memmove((u8*)v62,(u8*)v77,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 tl_std_tools_blake3__permute_msg((u8*)v81,(u8*)v62);
 tl_memmove((u8*)v62,(u8*)v81,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 tl_std_tools_blake3__permute_msg((u8*)v85,(u8*)v62);
 tl_memmove((u8*)v62,(u8*)v85,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 tl_std_tools_blake3__permute_msg((u8*)v89,(u8*)v62);
 tl_memmove((u8*)v62,(u8*)v89,64u);
 tl_std_tools_blake3__round((u8*)v5,(u8*)v62);
 v98=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(0UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(8UL)*4UL)));
 v105=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(1UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(9UL)*4UL)));
 v112=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(2UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(10UL)*4UL)));
 v119=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(3UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(11UL)*4UL)));
 v126=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(4UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(12UL)*4UL)));
 v133=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(5UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(13UL)*4UL)));
 v140=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(6UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(14UL)*4UL)));
 v147=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(7UL)*4UL)),tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(15UL)*4UL)));
 v155=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(8UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(0UL)*4UL)));
 v163=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(9UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(1UL)*4UL)));
 v171=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(10UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(2UL)*4UL)));
 v179=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(11UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(3UL)*4UL)));
 v187=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(12UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(4UL)*4UL)));
 v195=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(13UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(5UL)*4UL)));
 v203=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(14UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(6UL)*4UL)));
 v211=tl_xor_u32(tl_ld_u32(tl_ptr_add((u8*)v5,(u64)(15UL)*4UL)),tl_ld_u32(tl_ptr_add(p0,(u64)(7UL)*4UL)));
 tl_st_u32((u8*)v212,v98);
 tl_st_u32(tl_ptr_add((u8*)v212,4UL),v105);
 tl_st_u32(tl_ptr_add((u8*)v212,8UL),v112);
 tl_st_u32(tl_ptr_add((u8*)v212,12UL),v119);
 tl_st_u32(tl_ptr_add((u8*)v212,16UL),v126);
 tl_st_u32(tl_ptr_add((u8*)v212,20UL),v133);
 tl_st_u32(tl_ptr_add((u8*)v212,24UL),v140);
 tl_st_u32(tl_ptr_add((u8*)v212,28UL),v147);
 tl_st_u32(tl_ptr_add((u8*)v212,32UL),v155);
 tl_st_u32(tl_ptr_add((u8*)v212,36UL),v163);
 tl_st_u32(tl_ptr_add((u8*)v212,40UL),v171);
 tl_st_u32(tl_ptr_add((u8*)v212,44UL),v179);
 tl_st_u32(tl_ptr_add((u8*)v212,48UL),v187);
 tl_st_u32(tl_ptr_add((u8*)v212,52UL),v195);
 tl_st_u32(tl_ptr_add((u8*)v212,56UL),v203);
 tl_st_u32(tl_ptr_add((u8*)v212,60UL),v211);
 tl_memcpy(__ret,(u8*)v212,64u);
 return;
}
/* <std::tools::blake3::Digest as Copy>::copy */
void tl_std_tools_blake3__copy__2e478711(u8 *__ret, u8 *p0){
 u64 v1[4],v6[4];
 memset((u8*)v1,0,32u);
 tl_lang_array__copy__4f96dbbf((u8*)v6,p0);
 tl_memmove((u8*)v1,(u8*)v6,32u);
 tl_memcpy(__ret,(u8*)v1,32u);
 return;
}
/* <std::tools::blake3::Hasher>::finalize */
void tl_std_tools_blake3__finalize__00135f4d(u8 *__ret, u8 *p0){
 u32 v13=0;
 u64 v3[14],v4[14],v14[8],v15[8],v17[4],v18[4],v19[4],v22[4];
 tl_std_tools_blake3__root_output__9082eb7f((u8*)v3,p0);
 tl_memmove((u8*)v4,(u8*)v3,112u);
 v13=tl_or_u32(tl_ld_u32(tl_ptr_add((u8*)v4,108UL)),8u);
 tl_std_tools_blake3__compress((u8*)v14,(u8*)v4,tl_ptr_add((u8*)v4,32UL),tl_ld_u64(tl_ptr_add((u8*)v4,96UL)),tl_ld_u32(tl_ptr_add((u8*)v4,104UL)),v13);
 tl_memmove((u8*)v15,(u8*)v14,64u);
 tl_std_tools_blake3__first8((u8*)v17,(u8*)v15);
 tl_memmove((u8*)v18,(u8*)v17,32u);
 memset((u8*)v19,0,32u);
 tl_std_tools_blake3__words8_to_bytes((u8*)v22,(u8*)v18);
 tl_memmove((u8*)v19,(u8*)v22,32u);
 tl_memcpy(__ret,(u8*)v19,32u);
 return;
}
/* std::tools::blake3::first8 */
void tl_std_tools_blake3__first8(u8 *__ret, u8 *p0){
 u8 *v4=0,*v8=0,*v12=0,*v16=0,*v20=0,*v24=0,*v28=0,*v32=0;
 u64 v33[4];
 v4=tl_ptr_add(p0,(u64)(0UL)*4UL);
 v8=tl_ptr_add(p0,(u64)(1UL)*4UL);
 v12=tl_ptr_add(p0,(u64)(2UL)*4UL);
 v16=tl_ptr_add(p0,(u64)(3UL)*4UL);
 v20=tl_ptr_add(p0,(u64)(4UL)*4UL);
 v24=tl_ptr_add(p0,(u64)(5UL)*4UL);
 v28=tl_ptr_add(p0,(u64)(6UL)*4UL);
 v32=tl_ptr_add(p0,(u64)(7UL)*4UL);
 tl_memmove((u8*)v33,v4,4u);
 tl_memmove(tl_ptr_add((u8*)v33,4UL),v8,4u);
 tl_memmove(tl_ptr_add((u8*)v33,8UL),v12,4u);
 tl_memmove(tl_ptr_add((u8*)v33,12UL),v16,4u);
 tl_memmove(tl_ptr_add((u8*)v33,16UL),v20,4u);
 tl_memmove(tl_ptr_add((u8*)v33,20UL),v24,4u);
 tl_memmove(tl_ptr_add((u8*)v33,24UL),v28,4u);
 tl_memmove(tl_ptr_add((u8*)v33,28UL),v32,4u);
 tl_memcpy(__ret,(u8*)v33,32u);
 return;
}
/* std::tools::blake3::hash */
void tl_std_tools_blake3__hash(u8 *__ret, const u8 *p0){
 u64 v0[2],v1[235],v2[235],v5[4];
 tl_memcpy(v0,p0,16u);
 tl_std_tools_blake3__new__05359103((u8*)v1);
 tl_memmove((u8*)v2,(u8*)v1,1880u);
 tl_std_tools_blake3__update__4ce29084((u8*)v2,(u8*)v0);
 tl_std_tools_blake3__finalize__00135f4d((u8*)v5,(u8*)v2);
 tl_memcpy(__ret,(u8*)v5,32u);
 return;
}
/* std::tools::blake3::le_u32 */
u32 tl_std_tools_blake3__le_u32(u8 p0, u8 p1, u8 p2, u8 p3){
 return tl_or_u32(tl_or_u32(tl_or_u32(((u32)(((u64)(p0)))),tl_shl_u32(((u32)(((u64)(p1)))),(u32)(8u))),tl_shl_u32(((u32)(((u64)(p2)))),(u32)(16u))),tl_shl_u32(((u32)(((u64)(p3)))),(u32)(24u)));
}
/* <std::tools::blake3::Hasher>::new */
void tl_std_tools_blake3__new__05359103(u8 *__ret){
 u64 v0[235],v5[8],v12[4],v13[216];
 memset((u8*)v0,0,1880u);
 tl_memcpy((u8*)v0,tl_r_c36347e7db0f,32u);
 tl_st_u64(tl_ptr_add((u8*)v0,32UL),0UL);
 tl_lang_array__splat__3226d9f9((u8*)v5,((u8)0u));
 tl_memmove(tl_ptr_add((u8*)v0,40UL),(u8*)v5,64u);
 tl_st_u8(tl_ptr_add((u8*)v0,104UL),(u8)0u);
 tl_st_u8(tl_ptr_add((u8*)v0,105UL),(u8)0u);
 tl_st_u32(tl_ptr_add((u8*)v0,108UL),0u);
 tl_memcpy(tl_ptr_add((u8*)v0,112UL),tl_r_c36347e7db0f,32u);
 tl_lang_array__splat__d1b2f9e6((u8*)v12,0u);
 tl_lang_array__splat__1b5ea423((u8*)v13,(u8*)v12);
 tl_memmove(tl_ptr_add((u8*)v0,144UL),(u8*)v13,1728u);
 tl_st_u8(tl_ptr_add((u8*)v0,1872UL),(u8)0u);
 tl_memcpy(__ret,(u8*)v0,1880u);
 return;
}
/* std::tools::blake3::output_chaining_value */
void tl_std_tools_blake3__output_chaining_value(u8 *__ret, u8 *p0){
 u8 *v3=0;
 u64 v13[8],v14[8],v16[4];
 v3=p0;
 tl_std_tools_blake3__compress((u8*)v13,v3,tl_ptr_add(p0,32UL),tl_ld_u64(tl_ptr_add(p0,96UL)),tl_ld_u32(tl_ptr_add(p0,104UL)),tl_ld_u32(tl_ptr_add(p0,108UL)));
 tl_memmove((u8*)v14,(u8*)v13,64u);
 tl_std_tools_blake3__first8((u8*)v16,(u8*)v14);
 tl_memcpy(__ret,(u8*)v16,32u);
 return;
}
/* std::tools::blake3::parent_cv */
void tl_std_tools_blake3__parent_cv(u8 *__ret, u8 *p0, u8 *p1, u8 *p2, u32 p3){
 u64 v4[14],v5[14],v7[4];
 tl_std_tools_blake3__parent_output((u8*)v4,p0,p1,p2,p3);
 tl_memmove((u8*)v5,(u8*)v4,112u);
 tl_std_tools_blake3__output_chaining_value((u8*)v7,(u8*)v5);
 tl_memcpy(__ret,(u8*)v7,32u);
 return;
}
/* std::tools::blake3::parent_output */
void tl_std_tools_blake3__parent_output(u8 *__ret, u8 *p0, u8 *p1, u8 *p2, u32 p3){
 u8 *v8=0,*v12=0,*v16=0,*v20=0,*v24=0,*v28=0,*v32=0,*v36=0,*v40=0,*v44=0,*v48=0,*v52=0,*v56=0,*v60=0,*v64=0,*v68=0;
 u64 v4[8],v85[14],v89[4];
 v8=tl_ptr_add(p0,(u64)(0UL)*4UL);
 v12=tl_ptr_add(p0,(u64)(1UL)*4UL);
 v16=tl_ptr_add(p0,(u64)(2UL)*4UL);
 v20=tl_ptr_add(p0,(u64)(3UL)*4UL);
 v24=tl_ptr_add(p0,(u64)(4UL)*4UL);
 v28=tl_ptr_add(p0,(u64)(5UL)*4UL);
 v32=tl_ptr_add(p0,(u64)(6UL)*4UL);
 v36=tl_ptr_add(p0,(u64)(7UL)*4UL);
 v40=tl_ptr_add(p1,(u64)(0UL)*4UL);
 v44=tl_ptr_add(p1,(u64)(1UL)*4UL);
 v48=tl_ptr_add(p1,(u64)(2UL)*4UL);
 v52=tl_ptr_add(p1,(u64)(3UL)*4UL);
 v56=tl_ptr_add(p1,(u64)(4UL)*4UL);
 v60=tl_ptr_add(p1,(u64)(5UL)*4UL);
 v64=tl_ptr_add(p1,(u64)(6UL)*4UL);
 v68=tl_ptr_add(p1,(u64)(7UL)*4UL);
 tl_memmove((u8*)v4,v8,4u);
 tl_memmove(tl_ptr_add((u8*)v4,4UL),v12,4u);
 tl_memmove(tl_ptr_add((u8*)v4,8UL),v16,4u);
 tl_memmove(tl_ptr_add((u8*)v4,12UL),v20,4u);
 tl_memmove(tl_ptr_add((u8*)v4,16UL),v24,4u);
 tl_memmove(tl_ptr_add((u8*)v4,20UL),v28,4u);
 tl_memmove(tl_ptr_add((u8*)v4,24UL),v32,4u);
 tl_memmove(tl_ptr_add((u8*)v4,28UL),v36,4u);
 tl_memmove(tl_ptr_add((u8*)v4,32UL),v40,4u);
 tl_memmove(tl_ptr_add((u8*)v4,36UL),v44,4u);
 tl_memmove(tl_ptr_add((u8*)v4,40UL),v48,4u);
 tl_memmove(tl_ptr_add((u8*)v4,44UL),v52,4u);
 tl_memmove(tl_ptr_add((u8*)v4,48UL),v56,4u);
 tl_memmove(tl_ptr_add((u8*)v4,52UL),v60,4u);
 tl_memmove(tl_ptr_add((u8*)v4,56UL),v64,4u);
 tl_memmove(tl_ptr_add((u8*)v4,60UL),v68,4u);
 memset((u8*)v85,0,112u);
 tl_lang_array__copy__4f96dbbf((u8*)v89,p2);
 tl_memmove((u8*)v85,(u8*)v89,32u);
 tl_memmove(tl_ptr_add((u8*)v85,32UL),(u8*)v4,64u);
 tl_st_u64(tl_ptr_add((u8*)v85,96UL),0UL);
 tl_st_u32(tl_ptr_add((u8*)v85,104UL),64u);
 tl_st_u32(tl_ptr_add((u8*)v85,108UL),tl_or_u32(p3,4u));
 tl_memcpy(__ret,(u8*)v85,112u);
 return;
}
/* std::tools::blake3::permute_msg */
void tl_std_tools_blake3__permute_msg(u8 *__ret, u8 *p0){
 u8 *v4=0,*v8=0,*v12=0,*v16=0,*v20=0,*v24=0,*v28=0,*v32=0,*v36=0,*v40=0,*v44=0,*v48=0,*v52=0,*v56=0,*v60=0,*v64=0;
 u64 v65[8];
 v4=tl_ptr_add(p0,(u64)(2UL)*4UL);
 v8=tl_ptr_add(p0,(u64)(6UL)*4UL);
 v12=tl_ptr_add(p0,(u64)(3UL)*4UL);
 v16=tl_ptr_add(p0,(u64)(10UL)*4UL);
 v20=tl_ptr_add(p0,(u64)(7UL)*4UL);
 v24=tl_ptr_add(p0,(u64)(0UL)*4UL);
 v28=tl_ptr_add(p0,(u64)(4UL)*4UL);
 v32=tl_ptr_add(p0,(u64)(13UL)*4UL);
 v36=tl_ptr_add(p0,(u64)(1UL)*4UL);
 v40=tl_ptr_add(p0,(u64)(11UL)*4UL);
 v44=tl_ptr_add(p0,(u64)(12UL)*4UL);
 v48=tl_ptr_add(p0,(u64)(5UL)*4UL);
 v52=tl_ptr_add(p0,(u64)(9UL)*4UL);
 v56=tl_ptr_add(p0,(u64)(14UL)*4UL);
 v60=tl_ptr_add(p0,(u64)(15UL)*4UL);
 v64=tl_ptr_add(p0,(u64)(8UL)*4UL);
 tl_memmove((u8*)v65,v4,4u);
 tl_memmove(tl_ptr_add((u8*)v65,4UL),v8,4u);
 tl_memmove(tl_ptr_add((u8*)v65,8UL),v12,4u);
 tl_memmove(tl_ptr_add((u8*)v65,12UL),v16,4u);
 tl_memmove(tl_ptr_add((u8*)v65,16UL),v20,4u);
 tl_memmove(tl_ptr_add((u8*)v65,20UL),v24,4u);
 tl_memmove(tl_ptr_add((u8*)v65,24UL),v28,4u);
 tl_memmove(tl_ptr_add((u8*)v65,28UL),v32,4u);
 tl_memmove(tl_ptr_add((u8*)v65,32UL),v36,4u);
 tl_memmove(tl_ptr_add((u8*)v65,36UL),v40,4u);
 tl_memmove(tl_ptr_add((u8*)v65,40UL),v44,4u);
 tl_memmove(tl_ptr_add((u8*)v65,44UL),v48,4u);
 tl_memmove(tl_ptr_add((u8*)v65,48UL),v52,4u);
 tl_memmove(tl_ptr_add((u8*)v65,52UL),v56,4u);
 tl_memmove(tl_ptr_add((u8*)v65,56UL),v60,4u);
 tl_memmove(tl_ptr_add((u8*)v65,60UL),v64,4u);
 tl_memcpy(__ret,(u8*)v65,64u);
 return;
}
/* std::tools::blake3::quarter_round */
void tl_std_tools_blake3__quarter_round(u8 *__ret, u32 p0, u32 p1, u32 p2, u32 p3, u32 p4, u32 p5){
 u32 v6=0,v8=0,v12=0,v14=0,v18=0,v19=0,v21=0,v25=0,v27=0,v31=0;
 u64 v32[2];
 v6=tl_lang_int__wrapping_add__cabc8150(p0,p1);
 v8=tl_lang_int__wrapping_add__cabc8150(v6,p4);
 v12=tl_std_tools_blake3__rotr32(tl_xor_u32(p3,v8),16u);
 v14=tl_lang_int__wrapping_add__cabc8150(p2,v12);
 v18=tl_std_tools_blake3__rotr32(tl_xor_u32(p1,v14),12u);
 v19=tl_lang_int__wrapping_add__cabc8150(v8,v18);
 v21=tl_lang_int__wrapping_add__cabc8150(v19,p5);
 v25=tl_std_tools_blake3__rotr32(tl_xor_u32(v12,v21),8u);
 v27=tl_lang_int__wrapping_add__cabc8150(v14,v25);
 v31=tl_std_tools_blake3__rotr32(tl_xor_u32(v18,v27),7u);
 memset((u8*)v32,0,16u);
 tl_st_u32((u8*)v32,v21);
 tl_st_u32(tl_ptr_add((u8*)v32,4UL),v31);
 tl_st_u32(tl_ptr_add((u8*)v32,8UL),v27);
 tl_st_u32(tl_ptr_add((u8*)v32,12UL),v25);
 tl_memcpy(__ret,(u8*)v32,16u);
 return;
}
/* <std::tools::blake3::Hasher>::root_output */
void tl_std_tools_blake3__root_output__9082eb7f(u8 *__ret, u8 *p0){
 u64 v5=0;
 u64 v1[14],v4[14],v15[4],v17[4],v18[4],v26[14];
 tl_std_tools_blake3__chunk_output__37e593ae((u8*)v4,p0);
 tl_memmove((u8*)v1,(u8*)v4,112u);
 v5=((u64)(tl_ld_u8(tl_ptr_add(p0,1872UL))));
L0:;
 if((((u8)((v5)>(0UL)?1u:0u)))==0u) goto L1;
 v5=tl_sub_u64(v5,1UL);
 tl_memmove((u8*)v15,tl_ptr_add(tl_ptr_add(p0,144UL),(u64)(v5)*32UL),32u);
 tl_std_tools_blake3__output_chaining_value((u8*)v17,(u8*)v1);
 tl_memmove((u8*)v18,(u8*)v17,32u);
 tl_std_tools_blake3__parent_output((u8*)v26,(u8*)v15,(u8*)v18,tl_ptr_add(p0,112UL),tl_ld_u32(tl_ptr_add(p0,108UL)));
 tl_memmove((u8*)v1,(u8*)v26,112u);
 goto L0;
L1:;
 tl_memcpy(__ret,(u8*)v1,112u);
 return;
}
/* std::tools::blake3::rotr32 */
u32 tl_std_tools_blake3__rotr32(u32 p0, u32 p1){
 return tl_or_u32(tl_shr_u32(p0,(u32)(p1)),tl_shl_u32(p0,(u32)(tl_sub_u32(32u,p1))));
}
/* std::tools::blake3::round */
void tl_std_tools_blake3__round(u8 *p0, u8 *p1){
 u32 v28=0,v30=0,v32=0,v34=0,v61=0,v63=0,v65=0,v67=0,v94=0,v96=0,v98=0,v100=0,v127=0,v129=0,v131=0,v133=0;
 u32 v144=0,v146=0,v148=0,v150=0,v161=0,v163=0,v165=0,v167=0,v178=0,v180=0,v182=0,v184=0,v195=0,v197=0,v199=0,v201=0;
 u8 *v5=0,*v9=0,*v13=0,*v38=0,*v42=0,*v46=0,*v71=0,*v75=0,*v79=0,*v104=0,*v108=0,*v112=0,*v202=0;
 u64 v26[2],v59[2],v92[2],v125[2],v142[2],v159[2],v176[2],v193[2],v203[8];
 v5=tl_ptr_add(p0,(u64)(0UL)*4UL);
 v9=tl_ptr_add(p0,(u64)(4UL)*4UL);
 v13=tl_ptr_add(p0,(u64)(8UL)*4UL);
 tl_std_tools_blake3__quarter_round((u8*)v26,tl_ld_u32(v5),tl_ld_u32(v9),tl_ld_u32(v13),tl_ld_u32(tl_ptr_add(p0,(u64)(12UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(0UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(1UL)*4UL)));
 v28=tl_ld_u32((u8*)v26);
 v30=tl_ld_u32(tl_ptr_add((u8*)v26,4UL));
 v32=tl_ld_u32(tl_ptr_add((u8*)v26,8UL));
 v34=tl_ld_u32(tl_ptr_add((u8*)v26,12UL));
 v38=tl_ptr_add(p0,(u64)(1UL)*4UL);
 v42=tl_ptr_add(p0,(u64)(5UL)*4UL);
 v46=tl_ptr_add(p0,(u64)(9UL)*4UL);
 tl_std_tools_blake3__quarter_round((u8*)v59,tl_ld_u32(v38),tl_ld_u32(v42),tl_ld_u32(v46),tl_ld_u32(tl_ptr_add(p0,(u64)(13UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(2UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(3UL)*4UL)));
 v61=tl_ld_u32((u8*)v59);
 v63=tl_ld_u32(tl_ptr_add((u8*)v59,4UL));
 v65=tl_ld_u32(tl_ptr_add((u8*)v59,8UL));
 v67=tl_ld_u32(tl_ptr_add((u8*)v59,12UL));
 v71=tl_ptr_add(p0,(u64)(2UL)*4UL);
 v75=tl_ptr_add(p0,(u64)(6UL)*4UL);
 v79=tl_ptr_add(p0,(u64)(10UL)*4UL);
 tl_std_tools_blake3__quarter_round((u8*)v92,tl_ld_u32(v71),tl_ld_u32(v75),tl_ld_u32(v79),tl_ld_u32(tl_ptr_add(p0,(u64)(14UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(4UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(5UL)*4UL)));
 v94=tl_ld_u32((u8*)v92);
 v96=tl_ld_u32(tl_ptr_add((u8*)v92,4UL));
 v98=tl_ld_u32(tl_ptr_add((u8*)v92,8UL));
 v100=tl_ld_u32(tl_ptr_add((u8*)v92,12UL));
 v104=tl_ptr_add(p0,(u64)(3UL)*4UL);
 v108=tl_ptr_add(p0,(u64)(7UL)*4UL);
 v112=tl_ptr_add(p0,(u64)(11UL)*4UL);
 tl_std_tools_blake3__quarter_round((u8*)v125,tl_ld_u32(v104),tl_ld_u32(v108),tl_ld_u32(v112),tl_ld_u32(tl_ptr_add(p0,(u64)(15UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(6UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(7UL)*4UL)));
 v127=tl_ld_u32((u8*)v125);
 v129=tl_ld_u32(tl_ptr_add((u8*)v125,4UL));
 v131=tl_ld_u32(tl_ptr_add((u8*)v125,8UL));
 v133=tl_ld_u32(tl_ptr_add((u8*)v125,12UL));
 tl_std_tools_blake3__quarter_round((u8*)v142,v28,v63,v98,v133,tl_ld_u32(tl_ptr_add(p1,(u64)(8UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(9UL)*4UL)));
 v144=tl_ld_u32((u8*)v142);
 v146=tl_ld_u32(tl_ptr_add((u8*)v142,4UL));
 v148=tl_ld_u32(tl_ptr_add((u8*)v142,8UL));
 v150=tl_ld_u32(tl_ptr_add((u8*)v142,12UL));
 tl_std_tools_blake3__quarter_round((u8*)v159,v61,v96,v131,v34,tl_ld_u32(tl_ptr_add(p1,(u64)(10UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(11UL)*4UL)));
 v161=tl_ld_u32((u8*)v159);
 v163=tl_ld_u32(tl_ptr_add((u8*)v159,4UL));
 v165=tl_ld_u32(tl_ptr_add((u8*)v159,8UL));
 v167=tl_ld_u32(tl_ptr_add((u8*)v159,12UL));
 tl_std_tools_blake3__quarter_round((u8*)v176,v94,v129,v32,v67,tl_ld_u32(tl_ptr_add(p1,(u64)(12UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(13UL)*4UL)));
 v178=tl_ld_u32((u8*)v176);
 v180=tl_ld_u32(tl_ptr_add((u8*)v176,4UL));
 v182=tl_ld_u32(tl_ptr_add((u8*)v176,8UL));
 v184=tl_ld_u32(tl_ptr_add((u8*)v176,12UL));
 tl_std_tools_blake3__quarter_round((u8*)v193,v127,v30,v65,v100,tl_ld_u32(tl_ptr_add(p1,(u64)(14UL)*4UL)),tl_ld_u32(tl_ptr_add(p1,(u64)(15UL)*4UL)));
 v195=tl_ld_u32((u8*)v193);
 v197=tl_ld_u32(tl_ptr_add((u8*)v193,4UL));
 v199=tl_ld_u32(tl_ptr_add((u8*)v193,8UL));
 v201=tl_ld_u32(tl_ptr_add((u8*)v193,12UL));
 v202=p0;
 tl_st_u32((u8*)v203,v144);
 tl_st_u32(tl_ptr_add((u8*)v203,4UL),v161);
 tl_st_u32(tl_ptr_add((u8*)v203,8UL),v178);
 tl_st_u32(tl_ptr_add((u8*)v203,12UL),v195);
 tl_st_u32(tl_ptr_add((u8*)v203,16UL),v197);
 tl_st_u32(tl_ptr_add((u8*)v203,20UL),v146);
 tl_st_u32(tl_ptr_add((u8*)v203,24UL),v163);
 tl_st_u32(tl_ptr_add((u8*)v203,28UL),v180);
 tl_st_u32(tl_ptr_add((u8*)v203,32UL),v182);
 tl_st_u32(tl_ptr_add((u8*)v203,36UL),v199);
 tl_st_u32(tl_ptr_add((u8*)v203,40UL),v148);
 tl_st_u32(tl_ptr_add((u8*)v203,44UL),v165);
 tl_st_u32(tl_ptr_add((u8*)v203,48UL),v167);
 tl_st_u32(tl_ptr_add((u8*)v203,52UL),v184);
 tl_st_u32(tl_ptr_add((u8*)v203,56UL),v201);
 tl_st_u32(tl_ptr_add((u8*)v203,60UL),v150);
 tl_memmove(v202,(u8*)v203,64u);
 return;
}
/* <std::tools::blake3::Hasher>::update */
void tl_std_tools_blake3__update__4ce29084(u8 *p0, const u8 *p1){
 u8 v113=0;
 u32 v61=0,v63=0;
 u64 v2=0,v3=0,v8=0,v13=0,v27=0,v87=0,v91=0,v92=0,v93=0,v94=0,v96=0,v100=0,v101=0,v102=0;
 u8 *v78=0,*v109=0,*v112=0;
 u64 v1[2],v18[14],v19[14],v21[4],v22[4],v35[4],v41[8],v55[8],v56[8],v71[8],v72[8],v76[4];
 u64 v83[8];
 tl_memcpy(v1,p1,16u);
 v2=0UL;
L0:;
 v3=tl_lang_slice__len__1de54fcb((u8*)v1);
 if((((u8)((v2)<(v3)?1u:0u)))==0u) goto L1;
 v8=((u64)(tl_ld_u8(tl_ptr_add(p0,105UL))));
 v13=((u64)(tl_ld_u8(tl_ptr_add(p0,104UL))));
 if((((u8)((tl_add_u64(tl_mul_u64(v8,64UL),v13))>=(1024UL)?1u:0u)))==0u) goto L2;
 tl_std_tools_blake3__chunk_output__37e593ae((u8*)v18,p0);
 tl_memmove((u8*)v19,(u8*)v18,112u);
 tl_std_tools_blake3__output_chaining_value((u8*)v21,(u8*)v19);
 tl_memmove((u8*)v22,(u8*)v21,32u);
 v27=tl_lang_int__wrapping_add__983b1408(tl_ld_u64(tl_ptr_add(p0,32UL)),1UL);
 tl_std_tools_blake3__add_chunk_chaining_value__93f8f5b7(p0,(u8*)v22,v27);
 tl_lang_array__copy__4f96dbbf((u8*)v35,tl_ptr_add(p0,112UL));
 tl_memmove(p0,(u8*)v35,32u);
 tl_st_u64(tl_ptr_add(p0,32UL),v27);
 tl_lang_array__splat__3226d9f9((u8*)v41,((u8)0u));
 tl_memmove(tl_ptr_add(p0,40UL),(u8*)v41,64u);
 tl_st_u8(tl_ptr_add(p0,104UL),((u8)0u));
 tl_st_u8(tl_ptr_add(p0,105UL),((u8)0u));
 goto L3;
L2:;
L3:;
 if((((u8)((tl_ld_u8(tl_ptr_add(p0,104UL)))==(((u8)64u))?1u:0u)))==0u) goto L4;
 tl_std_tools_blake3__words_from_le_block((u8*)v55,tl_ptr_add(p0,40UL));
 tl_memmove((u8*)v56,(u8*)v55,64u);
 v61=tl_std_tools_blake3__chunk_start_flag__08665d06(p0);
 v63=tl_or_u32(tl_ld_u32(tl_ptr_add(p0,108UL)),v61);
 tl_std_tools_blake3__compress((u8*)v71,p0,(u8*)v56,tl_ld_u64(tl_ptr_add(p0,32UL)),64u,v63);
 tl_memmove((u8*)v72,(u8*)v71,64u);
 tl_std_tools_blake3__first8((u8*)v76,(u8*)v72);
 tl_memmove(p0,(u8*)v76,32u);
 v78=tl_ptr_add(p0,105UL);
 tl_st_u8(v78,tl_add_u8(tl_ld_u8(v78),((u8)1u)));
 tl_lang_array__splat__3226d9f9((u8*)v83,((u8)0u));
 tl_memmove(tl_ptr_add(p0,40UL),(u8*)v83,64u);
 tl_st_u8(tl_ptr_add(p0,104UL),((u8)0u));
 goto L5;
L4:;
L5:;
 v91=((u64)(tl_ld_u8(tl_ptr_add(p0,104UL))));
 v87=tl_sub_u64(64UL,v91);
 v93=tl_lang_slice__len__1de54fcb((u8*)v1);
 v92=tl_sub_u64(v93,v2);
 if((((u8)((v92)<(v87)?1u:0u)))==0u) goto L6;
 v94=v92;
 goto L7;
L6:;
 v94=v87;
L7:;
 v96=((u64)(tl_ld_u8(tl_ptr_add(p0,104UL))));
 v100=0UL;
 v101=v94;
L8:;
 if((v100)>=(v101)) goto L10;
 v102=v100;
 v109=tl_ld_ptr((u8*)v1);
 tl_memmove(tl_ptr_add(tl_ptr_add(p0,40UL),(u64)(tl_add_u64(v96,v102))*1UL),tl_ptr_add(v109,(u64)(tl_add_u64(v2,v102))*1UL),1u);
 v100=tl_add_u64(v100,1UL);
 goto L8;
L10:;
 v112=tl_ptr_add(p0,104UL);
 v113=tl_lang_int__narrow__fbd584d7(v94);
 tl_st_u8(v112,tl_add_u8(tl_ld_u8(v112),v113));
 v2=tl_add_u64(v2,v94);
 goto L0;
L1:;
 return;
}
/* std::tools::blake3::words8_to_bytes */
void tl_std_tools_blake3__words8_to_bytes(u8 *__ret, u8 *p0){
 u8 v5=0,v12=0,v19=0,v26=0,v31=0,v38=0,v45=0,v52=0,v57=0,v64=0,v71=0,v78=0,v83=0,v90=0,v97=0,v104=0;
 u8 v109=0,v116=0,v123=0,v130=0,v135=0,v142=0,v149=0,v156=0,v161=0,v168=0,v175=0,v182=0,v187=0,v194=0,v201=0,v208=0;
 u32 v11=0,v18=0,v25=0,v37=0,v44=0,v51=0,v63=0,v70=0,v77=0,v89=0,v96=0,v103=0,v115=0,v122=0,v129=0,v141=0;
 u32 v148=0,v155=0,v167=0,v174=0,v181=0,v193=0,v200=0,v207=0;
 u64 v209[4];
 v5=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(0UL)*4UL)));
 v11=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(0UL)*4UL)),(u32)(8u));
 v12=tl_lang_int__truncate__d4560a68(v11);
 v18=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(0UL)*4UL)),(u32)(16u));
 v19=tl_lang_int__truncate__d4560a68(v18);
 v25=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(0UL)*4UL)),(u32)(24u));
 v26=tl_lang_int__truncate__d4560a68(v25);
 v31=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(1UL)*4UL)));
 v37=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(1UL)*4UL)),(u32)(8u));
 v38=tl_lang_int__truncate__d4560a68(v37);
 v44=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(1UL)*4UL)),(u32)(16u));
 v45=tl_lang_int__truncate__d4560a68(v44);
 v51=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(1UL)*4UL)),(u32)(24u));
 v52=tl_lang_int__truncate__d4560a68(v51);
 v57=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(2UL)*4UL)));
 v63=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(2UL)*4UL)),(u32)(8u));
 v64=tl_lang_int__truncate__d4560a68(v63);
 v70=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(2UL)*4UL)),(u32)(16u));
 v71=tl_lang_int__truncate__d4560a68(v70);
 v77=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(2UL)*4UL)),(u32)(24u));
 v78=tl_lang_int__truncate__d4560a68(v77);
 v83=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(3UL)*4UL)));
 v89=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(3UL)*4UL)),(u32)(8u));
 v90=tl_lang_int__truncate__d4560a68(v89);
 v96=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(3UL)*4UL)),(u32)(16u));
 v97=tl_lang_int__truncate__d4560a68(v96);
 v103=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(3UL)*4UL)),(u32)(24u));
 v104=tl_lang_int__truncate__d4560a68(v103);
 v109=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(4UL)*4UL)));
 v115=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(4UL)*4UL)),(u32)(8u));
 v116=tl_lang_int__truncate__d4560a68(v115);
 v122=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(4UL)*4UL)),(u32)(16u));
 v123=tl_lang_int__truncate__d4560a68(v122);
 v129=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(4UL)*4UL)),(u32)(24u));
 v130=tl_lang_int__truncate__d4560a68(v129);
 v135=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(5UL)*4UL)));
 v141=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(5UL)*4UL)),(u32)(8u));
 v142=tl_lang_int__truncate__d4560a68(v141);
 v148=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(5UL)*4UL)),(u32)(16u));
 v149=tl_lang_int__truncate__d4560a68(v148);
 v155=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(5UL)*4UL)),(u32)(24u));
 v156=tl_lang_int__truncate__d4560a68(v155);
 v161=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(6UL)*4UL)));
 v167=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(6UL)*4UL)),(u32)(8u));
 v168=tl_lang_int__truncate__d4560a68(v167);
 v174=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(6UL)*4UL)),(u32)(16u));
 v175=tl_lang_int__truncate__d4560a68(v174);
 v181=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(6UL)*4UL)),(u32)(24u));
 v182=tl_lang_int__truncate__d4560a68(v181);
 v187=tl_lang_int__truncate__d4560a68(tl_ld_u32(tl_ptr_add(p0,(u64)(7UL)*4UL)));
 v193=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(7UL)*4UL)),(u32)(8u));
 v194=tl_lang_int__truncate__d4560a68(v193);
 v200=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(7UL)*4UL)),(u32)(16u));
 v201=tl_lang_int__truncate__d4560a68(v200);
 v207=tl_shr_u32(tl_ld_u32(tl_ptr_add(p0,(u64)(7UL)*4UL)),(u32)(24u));
 v208=tl_lang_int__truncate__d4560a68(v207);
 tl_st_u8((u8*)v209,v5);
 tl_st_u8(tl_ptr_add((u8*)v209,1UL),v12);
 tl_st_u8(tl_ptr_add((u8*)v209,2UL),v19);
 tl_st_u8(tl_ptr_add((u8*)v209,3UL),v26);
 tl_st_u8(tl_ptr_add((u8*)v209,4UL),v31);
 tl_st_u8(tl_ptr_add((u8*)v209,5UL),v38);
 tl_st_u8(tl_ptr_add((u8*)v209,6UL),v45);
 tl_st_u8(tl_ptr_add((u8*)v209,7UL),v52);
 tl_st_u8(tl_ptr_add((u8*)v209,8UL),v57);
 tl_st_u8(tl_ptr_add((u8*)v209,9UL),v64);
 tl_st_u8(tl_ptr_add((u8*)v209,10UL),v71);
 tl_st_u8(tl_ptr_add((u8*)v209,11UL),v78);
 tl_st_u8(tl_ptr_add((u8*)v209,12UL),v83);
 tl_st_u8(tl_ptr_add((u8*)v209,13UL),v90);
 tl_st_u8(tl_ptr_add((u8*)v209,14UL),v97);
 tl_st_u8(tl_ptr_add((u8*)v209,15UL),v104);
 tl_st_u8(tl_ptr_add((u8*)v209,16UL),v109);
 tl_st_u8(tl_ptr_add((u8*)v209,17UL),v116);
 tl_st_u8(tl_ptr_add((u8*)v209,18UL),v123);
 tl_st_u8(tl_ptr_add((u8*)v209,19UL),v130);
 tl_st_u8(tl_ptr_add((u8*)v209,20UL),v135);
 tl_st_u8(tl_ptr_add((u8*)v209,21UL),v142);
 tl_st_u8(tl_ptr_add((u8*)v209,22UL),v149);
 tl_st_u8(tl_ptr_add((u8*)v209,23UL),v156);
 tl_st_u8(tl_ptr_add((u8*)v209,24UL),v161);
 tl_st_u8(tl_ptr_add((u8*)v209,25UL),v168);
 tl_st_u8(tl_ptr_add((u8*)v209,26UL),v175);
 tl_st_u8(tl_ptr_add((u8*)v209,27UL),v182);
 tl_st_u8(tl_ptr_add((u8*)v209,28UL),v187);
 tl_st_u8(tl_ptr_add((u8*)v209,29UL),v194);
 tl_st_u8(tl_ptr_add((u8*)v209,30UL),v201);
 tl_st_u8(tl_ptr_add((u8*)v209,31UL),v208);
 tl_memcpy(__ret,(u8*)v209,32u);
 return;
}
/* std::tools::blake3::words_from_le_block */
void tl_std_tools_blake3__words_from_le_block(u8 *__ret, u8 *p0){
 u32 v17=0,v34=0,v51=0,v68=0,v85=0,v102=0,v119=0,v136=0,v153=0,v170=0,v187=0,v204=0,v221=0,v238=0,v255=0,v272=0;
 u8 *v4=0,*v21=0,*v38=0,*v55=0,*v72=0,*v89=0,*v106=0,*v123=0,*v140=0,*v157=0,*v174=0,*v191=0,*v208=0,*v225=0,*v242=0,*v259=0;
 u64 v273[8];
 v4=tl_ptr_add(p0,(u64)(0UL)*1UL);
 v17=tl_std_tools_blake3__le_u32(tl_ld_u8(v4),tl_ld_u8(tl_ptr_add(p0,(u64)(1UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(2UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(3UL)*1UL)));
 v21=tl_ptr_add(p0,(u64)(4UL)*1UL);
 v34=tl_std_tools_blake3__le_u32(tl_ld_u8(v21),tl_ld_u8(tl_ptr_add(p0,(u64)(5UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(6UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(7UL)*1UL)));
 v38=tl_ptr_add(p0,(u64)(8UL)*1UL);
 v51=tl_std_tools_blake3__le_u32(tl_ld_u8(v38),tl_ld_u8(tl_ptr_add(p0,(u64)(9UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(10UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(11UL)*1UL)));
 v55=tl_ptr_add(p0,(u64)(12UL)*1UL);
 v68=tl_std_tools_blake3__le_u32(tl_ld_u8(v55),tl_ld_u8(tl_ptr_add(p0,(u64)(13UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(14UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(15UL)*1UL)));
 v72=tl_ptr_add(p0,(u64)(16UL)*1UL);
 v85=tl_std_tools_blake3__le_u32(tl_ld_u8(v72),tl_ld_u8(tl_ptr_add(p0,(u64)(17UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(18UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(19UL)*1UL)));
 v89=tl_ptr_add(p0,(u64)(20UL)*1UL);
 v102=tl_std_tools_blake3__le_u32(tl_ld_u8(v89),tl_ld_u8(tl_ptr_add(p0,(u64)(21UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(22UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(23UL)*1UL)));
 v106=tl_ptr_add(p0,(u64)(24UL)*1UL);
 v119=tl_std_tools_blake3__le_u32(tl_ld_u8(v106),tl_ld_u8(tl_ptr_add(p0,(u64)(25UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(26UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(27UL)*1UL)));
 v123=tl_ptr_add(p0,(u64)(28UL)*1UL);
 v136=tl_std_tools_blake3__le_u32(tl_ld_u8(v123),tl_ld_u8(tl_ptr_add(p0,(u64)(29UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(30UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(31UL)*1UL)));
 v140=tl_ptr_add(p0,(u64)(32UL)*1UL);
 v153=tl_std_tools_blake3__le_u32(tl_ld_u8(v140),tl_ld_u8(tl_ptr_add(p0,(u64)(33UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(34UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(35UL)*1UL)));
 v157=tl_ptr_add(p0,(u64)(36UL)*1UL);
 v170=tl_std_tools_blake3__le_u32(tl_ld_u8(v157),tl_ld_u8(tl_ptr_add(p0,(u64)(37UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(38UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(39UL)*1UL)));
 v174=tl_ptr_add(p0,(u64)(40UL)*1UL);
 v187=tl_std_tools_blake3__le_u32(tl_ld_u8(v174),tl_ld_u8(tl_ptr_add(p0,(u64)(41UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(42UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(43UL)*1UL)));
 v191=tl_ptr_add(p0,(u64)(44UL)*1UL);
 v204=tl_std_tools_blake3__le_u32(tl_ld_u8(v191),tl_ld_u8(tl_ptr_add(p0,(u64)(45UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(46UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(47UL)*1UL)));
 v208=tl_ptr_add(p0,(u64)(48UL)*1UL);
 v221=tl_std_tools_blake3__le_u32(tl_ld_u8(v208),tl_ld_u8(tl_ptr_add(p0,(u64)(49UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(50UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(51UL)*1UL)));
 v225=tl_ptr_add(p0,(u64)(52UL)*1UL);
 v238=tl_std_tools_blake3__le_u32(tl_ld_u8(v225),tl_ld_u8(tl_ptr_add(p0,(u64)(53UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(54UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(55UL)*1UL)));
 v242=tl_ptr_add(p0,(u64)(56UL)*1UL);
 v255=tl_std_tools_blake3__le_u32(tl_ld_u8(v242),tl_ld_u8(tl_ptr_add(p0,(u64)(57UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(58UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(59UL)*1UL)));
 v259=tl_ptr_add(p0,(u64)(60UL)*1UL);
 v272=tl_std_tools_blake3__le_u32(tl_ld_u8(v259),tl_ld_u8(tl_ptr_add(p0,(u64)(61UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(62UL)*1UL)),tl_ld_u8(tl_ptr_add(p0,(u64)(63UL)*1UL)));
 tl_st_u32((u8*)v273,v17);
 tl_st_u32(tl_ptr_add((u8*)v273,4UL),v34);
 tl_st_u32(tl_ptr_add((u8*)v273,8UL),v51);
 tl_st_u32(tl_ptr_add((u8*)v273,12UL),v68);
 tl_st_u32(tl_ptr_add((u8*)v273,16UL),v85);
 tl_st_u32(tl_ptr_add((u8*)v273,20UL),v102);
 tl_st_u32(tl_ptr_add((u8*)v273,24UL),v119);
 tl_st_u32(tl_ptr_add((u8*)v273,28UL),v136);
 tl_st_u32(tl_ptr_add((u8*)v273,32UL),v153);
 tl_st_u32(tl_ptr_add((u8*)v273,36UL),v170);
 tl_st_u32(tl_ptr_add((u8*)v273,40UL),v187);
 tl_st_u32(tl_ptr_add((u8*)v273,44UL),v204);
 tl_st_u32(tl_ptr_add((u8*)v273,48UL),v221);
 tl_st_u32(tl_ptr_add((u8*)v273,52UL),v238);
 tl_st_u32(tl_ptr_add((u8*)v273,56UL),v255);
 tl_st_u32(tl_ptr_add((u8*)v273,60UL),v272);
 tl_memcpy(__ret,(u8*)v273,64u);
 return;
}
