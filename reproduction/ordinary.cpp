#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>
using namespace std;

// Verify that an even n>8 with ternary digit sum <= W gives a ternary 2 in 2^n.
constexpr int K=4, B=81, P=160;
constexpr unsigned M=B*B;
int W;
int wt(int d){int s=0;while(d){s+=d%3;d/=3;}return s;}
bool clean(unsigned d){while(d){if(d%3==2)return false;d/=3;}return true;}
struct Option {int d,w;};
Option options[B][B][17];
unsigned long step[P][B];
int c0[P]; 
mpz_class powers[2*P+10], scale[P], mult[P][B], mod, val[P+1], quotient[P+1], prod[P+1];
long long nodes=0, ends=0;
int deepest=0;
void visit(int j,int left) {
    ++nodes;
    deepest=max(deepest,j);
    if (j==P) {gmp_printf("UNRESOLVED %Zd\n",val[j].get_mpz_t());exit(1);}
    auto& y=val[j]; auto& z=quotient[j];
    mpz_tdiv_q(z.get_mpz_t(),y.get_mpz_t(),scale[j].get_mpz_t());
    unsigned long low=mpz_fdiv_ui(z.get_mpz_t(),M);
    if(left==0) {
        ++ends;
        while(z>0) {
            if(!clean(mpz_tdiv_q_ui(z.get_mpz_t(),z.get_mpz_t(),M)))return;
        }
        gmp_printf("UNRESOLVED END %Zd\n",y.get_mpz_t());exit(1);
    }
    unsigned long ymod=mpz_fdiv_ui(y.get_mpz_t(),M);
    auto* op=options[(ymod*step[j][1])%B][low%B];
    for(;op->w<=left;op++) {
        int d=op->d;
        if(op->w==left && !clean((low+ymod*step[j][d])%M/B)) continue;
        if (d==0) val[j+K]=y;
        else {
           prod[j]=y*mult[j][d];
           val[j+K]=prod[j]%mod;
        }
        visit(j+K,left-op->w);
    }
}
void test(int a,int r) {
    long long init=nodes;
    mod=powers[P+r+1];
    mpz_class g=-2, base;
    if (a<0) {mpz_pow_ui(base.get_mpz_t(),g.get_mpz_t(),-a);mpz_invert(base.get_mpz_t(),base.get_mpz_t(),mod.get_mpz_t());}
    else mpz_pow_ui(base.get_mpz_t(),g.get_mpz_t(),a);
    for(int j=0;j<P;j+=K){
        scale[j]=powers[r+1+j];
        mpz_powm(mult[j][1].get_mpz_t(),g.get_mpz_t(),powers[r+j].get_mpz_t(),mod.get_mpz_t());
        mult[j][0]=1;
        for(int d=0;d<B;d++){
            if(d>1)mult[j][d]=(mult[j][d-1]*mult[j][1])%mod;
            mpz_class q=(mult[j][d]-1)/scale[j];step[j][d]=mpz_fdiv_ui(q.get_mpz_t(),M);
        }
    }
    for(int d=1;d<B;d++)if(d%3!=0){
        int weight= a<0 ? 2*r-wt(-a-1)+wt(d-1) : wt(a)+wt(d);
        if(weight>W)continue;
        val[K]=(base*mult[0][d])%mod;
        mpz_class q=val[K]%powers[r+1+K];
        bool ok=true;
        while(q>0)if(!clean(mpz_tdiv_q_ui(q.get_mpz_t(),q.get_mpz_t(),M))){ok=false;break;}
        if(ok)visit(K,W-weight);
    }
    printf("a=%d r=%d nodes=%lld deepest=%d\n",a,r,nodes-init,deepest);
    fflush(stdout);
}
int main(int argc,char**argv){
    W=argc>1?atoi(argv[1]):18;
    powers[0]=1;for(int i=1;i<2*P+10;i++)powers[i]=powers[i-1]*3;
    for(int c=1;c<B;c++)if(c%3)for(int z=0;z<B;z++){
        int h=0;
        for(int w=0;w<=2*K;w++)for(int d=0;d<B;d++)if(wt(d)==w && clean((z+c*d)%B))options[c][z][h++]={d,w};
        assert(h==16);options[c][z][h]={0,1000};
    }
    for(int a:{0,2,8,-1,-3})for(int r=(a==8 || a==-1)?3:2;r<=(a<0?(W+wt(-a-1))/2:P-1);r++)test(a,r);
    printf("W=%d P=%d K=%d nodes=%lld ends=%lld deepest=%d OK\n",W,P,K,nodes,ends,deepest);
}
