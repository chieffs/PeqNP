#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
static uint32_t w[16], tgt; static int K, op[16], A[16], B[16];
static void found(int n){ for(int g=6;g<n;g++) printf("%s:%d,%d ", op[g]?"or":"and", A[g], B[g]); printf("out=%d\n", n-1); exit(0); }
static void dfs(int n){
  for(int i=0;i<n;i++) if(w[i]==tgt){ printf("(target is wire %d) ", i); found(n); }
  if(n-6==K) return;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int o=0;o<2;o++){
    uint32_t v = o ? (w[a]|w[b]) : (w[a]&w[b]);
    int dup=0; for(int i=0;i<n;i++) if(w[i]==v){dup=1;break;}
    if(dup) continue;
    w[n]=v; op[n]=o; A[n]=a; B[n]=b;
    if(n-6+1==K){ if(v==tgt){ found(n+1);} continue; }
    dfs(n+1);
  }
}
int main(int c,char**v){ uint64_t T=strtoull(v[1],0,10); K=atoi(v[2]); int p=0;
  for(int i=0;i<6;i++) for(int j=i;j<6;j++,p++){ for(int k=0;k<6;k++) if(k==i||k==j) w[k]|=1u<<p; if((T>>(6*i+j))&1) tgt|=1u<<p; }
  dfs(6); printf("none with <= %d gates\n", K); return 1; }
