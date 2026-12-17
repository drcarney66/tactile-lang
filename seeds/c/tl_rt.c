/* Tactile header-free ISO C99 runtime. */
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

extern char **environ;
extern void *calloc(tl_usize, tl_usize);
extern void free(void *);
extern int posix_memalign(void **, tl_usize, tl_usize);
extern void *memcpy(void *, const void *, tl_usize);
extern void *memmove(void *, const void *, tl_usize);
extern void *memset(void *, int, tl_usize);
extern int memcmp(const void *, const void *, tl_usize);
extern tl_usize strlen(const char *);
extern char *strchr(const char *, int);
extern tl_isize read(int, void *, tl_usize);
extern tl_isize write(int, const void *, tl_usize);
extern int close(int);
extern int openat(int, const char *, int, ...);
extern int fstat(int, void *);
extern int fstatat(int, const char *, void *, int);
extern int mkdirat(int, const char *, u32);
extern int unlinkat(int, const char *, int);
extern int renameat(int, const char *, int, const char *);
extern void *opendir(const char *);
extern void *readdir(void *);
extern int closedir(void *);
extern int dirfd(void *);
extern char *getcwd(char *, tl_usize);
extern int clock_gettime(int, void *);
extern int getrlimit(int, void *);
extern void *mmap(void *, tl_usize, int, int, int, i64);
extern int munmap(void *, tl_usize);
extern void abort(void);
extern void _exit(int);
extern int posix_spawnp(int *, const char *, const void *, const void *, char *const [], char *const []);
extern int waitpid(int, int *, int);

#ifdef __APPLE__
extern int *__error(void);
extern int _NSGetExecutablePath(char *, u32 *);
extern void arc4random_buf(void *, tl_usize);
#define TL_ERRNO (*__error())
#define TL_AT_FDCWD (-2)
#define TL_AT_REMOVEDIR 0x80
#define TL_O_CREAT 0x200
#define TL_O_EXCL 0x800
#define TL_O_TRUNC 0x400
#define TL_O_APPEND 0x8
#define TL_O_CLOEXEC 0x1000000
#define TL_CLOCK_REALTIME 0
#define TL_CLOCK_MONOTONIC 6
#define TL_MAP_PRIVATE 2
#define TL_MAP_SHARED 1
#define TL_MAP_ANON 0x1000
#define TL_RLIMIT_STACK 3
#define TL_RLIMIT_NOFILE 8
#define TL_RLIMIT_AS 5
#define TL_DTYPE_OFF 20UL
#define TL_DNAME_OFF 21UL
static u32 tl_st_mode(const u8 *b){u16 m=0u;memcpy(&m,b+4,2UL);return (u32)m;}
static u64 tl_st_size(const u8 *b){i64 v=0L;memcpy(&v,b+96,8UL);return (u64)v;}
static u64 tl_st_msec(const u8 *b){i64 v=0L;memcpy(&v,b+48,8UL);return (u64)v;}
static u64 tl_st_mnsec(const u8 *b){i64 v=0L;memcpy(&v,b+56,8UL);return (u64)v;}
#else
extern int *__errno_location(void);
extern tl_isize readlink(const char *, char *, tl_usize);
extern tl_isize getrandom(void *, tl_usize, unsigned int);
#define TL_ERRNO (*__errno_location())
#define TL_AT_FDCWD (-100)
#define TL_AT_REMOVEDIR 0x200
#define TL_O_CREAT 0100
#define TL_O_EXCL 0200
#define TL_O_TRUNC 01000
#define TL_O_APPEND 02000
#define TL_O_CLOEXEC 02000000
#define TL_CLOCK_REALTIME 0
#define TL_CLOCK_MONOTONIC 1
#define TL_MAP_PRIVATE 2
#define TL_MAP_SHARED 1
#define TL_MAP_ANON 0x20
#define TL_RLIMIT_STACK 3
#define TL_RLIMIT_NOFILE 7
#define TL_RLIMIT_AS 9
#define TL_DTYPE_OFF 18UL
#define TL_DNAME_OFF 19UL
#if defined(__aarch64__)
static u32 tl_st_mode(const u8 *b){u32 m=0u;memcpy(&m,b+16,4UL);return m;}
#else
static u32 tl_st_mode(const u8 *b){u32 m=0u;memcpy(&m,b+24,4UL);return m;}
#endif
static u64 tl_st_size(const u8 *b){i64 v=0L;memcpy(&v,b+48,8UL);return (u64)v;}
static u64 tl_st_msec(const u8 *b){i64 v=0L;memcpy(&v,b+88,8UL);return (u64)v;}
static u64 tl_st_mnsec(const u8 *b){i64 v=0L;memcpy(&v,b+96,8UL);return (u64)v;}
#endif

static tl_slice_u8 *g_argv_buf=(tl_slice_u8 *)0; static tl_usize g_argv_len=0UL;
static tl_env_pair *g_envp_buf=(tl_env_pair *)0; static tl_usize g_envp_len=0UL; static u32 g_envp_ready=0u;
static void tl_rt_init_envp(void){
 if(g_envp_ready)return;
 g_envp_ready=1u;
 if(!environ)return;
 tl_usize n=0UL; while(environ[n])n++;
 if(n==0UL)return;
 tl_env_pair *arr=(tl_env_pair *)calloc(n,sizeof(tl_env_pair));
 if(!arr)_exit(137);
 for(tl_usize i=0UL;i<n;i++){
  const char *e=environ[i],*eq=strchr(e,'=');
  arr[i].key.ptr=(const u8 *)e; arr[i].key.len=eq?(tl_usize)(eq-e):strlen(e);
  if(eq){arr[i].val.ptr=(const u8 *)(eq+1);arr[i].val.len=strlen(eq+1);}else{arr[i].val.ptr=(const u8 *)"";arr[i].val.len=0UL;}
 }
 g_envp_buf=arr; g_envp_len=n;
}
static void tl_rt_init_args(int argc,char **argv){
 free(g_argv_buf); g_argv_buf=(tl_slice_u8 *)0; g_argv_len=0UL;
 if(argc>0&&argv){
  tl_usize n=(tl_usize)argc;
  tl_slice_u8 *arr=(tl_slice_u8 *)calloc(n,sizeof(tl_slice_u8));
  if(!arr)_exit(137);
  for(tl_usize i=0UL;i<n;i++){const char *a=argv[i]?argv[i]:"";arr[i].ptr=(const u8 *)a;arr[i].len=strlen(a);}
  g_argv_buf=arr; g_argv_len=n;
 }
 tl_rt_init_envp();
}
tl_slice_argv tl_a64_rt_argv(void){tl_slice_argv r;r.ptr=g_argv_buf;r.len=g_argv_len;return r;}
tl_slice_envp tl_a64_rt_envp(void){tl_rt_init_envp();tl_slice_envp r;r.ptr=g_envp_buf;r.len=g_envp_len;return r;}

static u8 *tl_dangling(tl_usize a){return (u8 *)(a?a:1UL);}
u8 *tl_a64_try_alloc_bytes(tl_usize sz,tl_usize al){if(sz==0UL)return tl_dangling(al);tl_usize a=al<sizeof(void *)?sizeof(void *):al;void *p=(void *)0;return posix_memalign(&p,a,sz)==0?(u8 *)p:(u8 *)0;}
u8 *tl_a64_alloc_bytes(tl_usize sz,tl_usize al){u8 *p=tl_a64_try_alloc_bytes(sz,al);if(!p)_exit(137);return p;}
void tl_a64_dealloc_bytes(u8 *p,tl_usize sz,tl_usize al){(void)al;if(sz&&p)free(p);}
u8 *tl_a64_realloc_bytes(u8 *p,tl_usize osz,tl_usize nsz,tl_usize al){u8 *np=tl_a64_alloc_bytes(nsz,al);tl_usize n=osz<nsz?osz:nsz;if(n&&p)memcpy(np,p,n);tl_a64_dealloc_bytes(p,osz,al);return np;}

static int tl_dirfd(i32 fd){return fd==-100?TL_AT_FDCWD:(int)fd;}
static int tl_oflags(u32 lf){u32 a=lf&3u;int hf=a==1u?1:(a==2u?2:0);if(lf&0100u)hf|=TL_O_CREAT;if(lf&0200u)hf|=TL_O_EXCL;if(lf&01000u)hf|=TL_O_TRUNC;if(lf&02000u)hf|=TL_O_APPEND;if(lf&02000000u)hf|=TL_O_CLOEXEC;return hf;}
static void tl_u32_le(u8 *b,tl_usize o,u32 v){b[o]=(u8)v;b[o+1]=(u8)(v>>8);b[o+2]=(u8)(v>>16);b[o+3]=(u8)(v>>24);}
static void tl_u64_le(u8 *b,tl_usize o,u64 v){tl_u32_le(b,o,(u32)v);tl_u32_le(b,o+4,(u32)(v>>32));}
tl_isize tl_a64_sys_write(i32 fd,const u8 *p,tl_usize n){tl_isize r=write(fd,p,n);return r<0L?-(tl_isize)TL_ERRNO:r;}
tl_isize tl_a64_sys_read(i32 fd,u8 *p,tl_usize n){tl_isize r=read(fd,p,n);return r<0L?-(tl_isize)TL_ERRNO:r;}
i32 tl_a64_sys_close(i32 fd){return close(fd)<0?-(i32)TL_ERRNO:0;}
i32 tl_a64_sys_openat(i32 dfd,const u8 *pz,u32 fl,u32 m){int r=openat(tl_dirfd(dfd),(const char *)pz,tl_oflags(fl),(int)m);return r<0?-(i32)TL_ERRNO:(i32)r;}
i32 tl_a64_sys_open(const u8 *pz,u32 fl,u32 m){return tl_a64_sys_openat(-100,pz,fl,m);}
i32 tl_a64_sys_fstat(i32 fd,u8 *raw144){u8 st[160];if(fstat(fd,(void *)st)<0)return -(i32)TL_ERRNO;u32 m=tl_st_mode(st);memset(raw144,0,144UL);tl_u32_le(raw144,16UL,m);tl_u32_le(raw144,24UL,m);tl_u64_le(raw144,48UL,tl_st_size(st));tl_u64_le(raw144,88UL,tl_st_msec(st));tl_u64_le(raw144,96UL,tl_st_mnsec(st));return 0;}
i32 tl_a64_rt_mkdirat(i32 dfd,const u8 *pz,u32 m){return mkdirat(tl_dirfd(dfd),(const char *)pz,m)<0?-(i32)TL_ERRNO:0;}
i32 tl_a64_rt_unlinkat(i32 dfd,const u8 *pz,u32 fl){return unlinkat(tl_dirfd(dfd),(const char *)pz,(fl&0x200u)?TL_AT_REMOVEDIR:0)<0?-(i32)TL_ERRNO:0;}
i32 tl_a64_rt_renameat(i32 od,const u8 *oz,i32 nd,const u8 *nz){return renameat(tl_dirfd(od),(const char *)oz,tl_dirfd(nd),(const char *)nz)<0?-(i32)TL_ERRNO:0;}
tl_isize tl_a64_rt_readdir(const u8 *pz,u8 *ptr,tl_usize len){
 void *d=opendir((const char *)pz); if(!d)return -(tl_isize)TL_ERRNO;
 int dfd=dirfd(d); tl_usize pos=0UL;
 for(;;){
  TL_ERRNO=0; u8 *ent=(u8 *)readdir(d);
  if(!ent){int e=TL_ERRNO;closedir(d);return e?-(tl_isize)e:(tl_isize)pos;}
  const char *nm=(const char *)(ent+TL_DNAME_OFF);
  if(nm[0]=='.'&&(nm[1]=='\0'||(nm[1]=='.'&&nm[2]=='\0')))continue;
  u8 dt=ent[TL_DTYPE_OFF]; int is_dir=0;
  if(dt==4u)is_dir=1; else if(dt!=8u){u8 st[160];if(dfd>=0&&fstatat(dfd,nm,(void *)st,0)==0)is_dir=((tl_st_mode(st)&0xf000u)==0x4000u);}
  tl_usize nlen=strlen(nm);
  if(nlen>len||pos>len||(nlen+2UL)>(len-pos)){closedir(d);return -34L;}
  ptr[pos++]=is_dir?(u8)'D':(u8)'F'; memcpy(ptr+pos,nm,nlen); pos+=nlen; ptr[pos++]=0u;
 }
}
tl_isize tl_a64_rt_getcwd(u8 *p,tl_usize n){return n==0UL?-34L:(getcwd((char *)p,n)?(tl_isize)strlen((const char *)p):-(tl_isize)TL_ERRNO);}
tl_isize tl_a64_rt_current_exe(u8 *p,tl_usize n){
#ifdef __APPLE__
 u32 sz=(u32)(n>0xffffffffUL?0xffffffffUL:n); return _NSGetExecutablePath((char *)p,&sz)==0?(tl_isize)strlen((const char *)p):-34L;
#else
 tl_isize r=readlink("/proc/self/exe",(char *)p,n); return r<0L?-(tl_isize)TL_ERRNO:((tl_usize)r>=n?-34L:r);
#endif
}
i32 tl_a64_rt_exec(const u8 *argv_nul,tl_usize argc){
 if(!argv_nul||argc==0UL)return -22;
 char **argv=(char **)calloc(argc+1UL,sizeof(char *)); if(!argv)return -12;
 const char *p=(const char *)argv_nul;
 for(tl_usize i=0UL;i<argc;i++){argv[i]=(char *)(tl_usize)p;p+=strlen(p)+1UL;}
 int pid=0; int rc=posix_spawnp(&pid,argv[0],(const void *)0,(const void *)0,argv,environ); free(argv);
 if(rc!=0)return -(i32)rc;
 int st=0,w; do{w=waitpid(pid,&st,0);}while(w<0&&TL_ERRNO==4);
 if(w<0)return -(i32)TL_ERRNO;
 if((st&0x7f)==0)return (st>>8)&0xff;
 if(((i8)((st&0x7f)+1)>>1)>0)return 128+(st&0x7f);
 return 1;
}
i32 tl_a64_sys_clock_gettime(i32 clk,void *outp){i64 ts[2];if(clock_gettime(clk==1?TL_CLOCK_MONOTONIC:TL_CLOCK_REALTIME,(void *)ts)<0)return -(i32)TL_ERRNO;memcpy(outp,ts,16UL);return 0;}
i32 tl_a64_sys_getrlimit(u32 res,void *outp){u64 rl[2];int hr=res==9u?TL_RLIMIT_AS:(res==7u?TL_RLIMIT_NOFILE:TL_RLIMIT_STACK);if(getrlimit(hr,(void *)rl)<0)return -(i32)TL_ERRNO;memcpy(outp,rl,16UL);return 0;}
tl_isize tl_a64_sys_getrandom(u8 *p,tl_usize n,u32 fl){
#ifdef __APPLE__
 (void)fl; arc4random_buf((void *)p,n); return (tl_isize)n;
#else
 tl_isize r=getrandom((void *)p,n,(unsigned int)fl); return r<0L?-(tl_isize)TL_ERRNO:r;
#endif
}
void *tl_a64_sys_mmap(void *a,tl_usize n,u32 pr,u32 fl,i32 fd,i64 off){int hf=((fl&2u)?TL_MAP_PRIVATE:0)|((fl&1u)?TL_MAP_SHARED:0)|((fl&0x20u)?TL_MAP_ANON:0);void *p=mmap(a,n,(int)pr,hf,fd,off);return p==(void *)(tl_isize)-1L?(void *)(tl_isize)(-(tl_isize)TL_ERRNO):p;}
i32 tl_a64_sys_munmap(void *a,tl_usize n){return munmap(a,n)<0?-(i32)TL_ERRNO:0;}
void tl_a64_sys_exit(i32 code){_exit(code);}
void tl_a64_trap(u64 kind){(void)kind;{tl_isize _r=write(2,"tactile trap\n",13UL);(void)_r;}abort();}

static tl_eff_frame *tl_eff_top=(tl_eff_frame *)0;
static tl_fail_frame *tl_fail_top=(tl_fail_frame *)0;
static u32 tl_fail_active=0u;
void tl_a64_eff_push(tl_eff_frame *f,u64 tag,tl_eff_fn fn,void *ctx){f->prev=tl_eff_top;f->op_tag=tag;f->fn=fn;f->ctx=ctx;tl_eff_top=f;}
void tl_a64_eff_pop(tl_eff_frame *f){tl_eff_top=f->prev;}
u64 tl_a64_eff_dispatch(u64 tag,const void *arg,void *ret){
 for(tl_eff_frame *f=tl_eff_top;f;f=f->prev){
  if(f->op_tag==tag){tl_eff_frame *s=tl_eff_top;tl_eff_top=f->prev;f->fn(f->ctx,arg,ret);tl_eff_top=s;return 1UL;}
 }
 return 0UL;
}
void tl_a64_fail_push(tl_fail_frame *f,u64 tag,void *dst,tl_usize sz){
 f->prev=tl_fail_top;f->saved_eff_top=tl_eff_top;f->payload_dst=dst;f->payload_size=sz;f->type_tag=tag;f->caught=0u;f->_pad=0u;tl_fail_top=f;
}
void tl_a64_fail_pop(tl_fail_frame *f){tl_fail_top=f->prev;}
void tl_a64_fail_throw(u64 tag,const void *payload,tl_usize sz){
 for(tl_fail_frame *f=tl_fail_top;f;f=f->prev){
  if(f->type_tag==tag||f->type_tag==0UL){
   tl_usize n=sz; if(f->payload_size>0UL&&n>f->payload_size)n=f->payload_size;
   if(f->payload_dst&&payload&&n>0UL)memcpy(f->payload_dst,payload,n);
   f->caught=1u; tl_eff_top=f->saved_eff_top; tl_fail_top=f->prev; tl_fail_active=1u; return;
  }
 }
 {tl_isize _r=write(2,"tactile unhandled Fail\n",23UL);(void)_r;} abort();
}
u32 tl_a64_fail_is_active(void){return tl_fail_active;}
u32 tl_a64_fail_take_caught(tl_fail_frame *f){if(f->caught){f->caught=0u;tl_fail_active=0u;return 1u;}return 0u;}

extern u8 tl_main(void);
int main(int argc,char **argv){tl_rt_init_args(argc,argv);return (int)tl_main();}
