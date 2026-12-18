// Exhaustive ordinary ternary digit-sum search for Erdos #406.
// g++ -O3 -march=native -std=c++17 -fopenmp search.cpp -lgmpxx -lgmp -o search
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using namespace std;
using U = unsigned long;
static_assert(sizeof(U)==8);
constexpr int B=5, R=243, H=0, P=160, K=35;
constexpr U pow3(int k){return k ? 3*pow3(k-1) : 1;}
static_assert(pow3(B)==R && K+B<=40 && P%B==0 && K%B==0);
constexpr U bias=H*pow3(K);
int wt(int d){
    assert(d>=0); int k=0;
    while(d){k+=d%3; d=d/3;}return k;
}
bool clean[R*R];
struct Move{uint8_t d,w;};
struct List{Move x[(1<<B)+1];};
List tab[R][R];
void init(){
    for(int z=0;z<R*R;z++){
        clean[z]=true;
        for(int x=z;x;x/=3) if(x%3==2) clean[z]=false;
    }
    for(int s=0;s<R;s++) if(s%3)
    for(int z=0;z<R;z++){
        auto &l=tab[s][z];int m=0;
        for(int d=0;d<R;d++) if(clean[(z+s*d+R*R)%R])
            l.x[m++]={(uint8_t)d,(uint8_t)wt(d)};
        assert(m==(1<<B));
        sort(l.x,l.x+m,[](Move a,Move b){return a.w<b.w;});
        l.x[m]={0,100};
    }
}
mpz_class power3(int n){
    mpz_class x; mpz_ui_pow_ui(x.get_mpz_t(),3,n); return x;
}
mpz_class inverse(const mpz_class& a,const mpz_class& m){
    mpz_class b; if(!mpz_invert(b.get_mpz_t(),a.get_mpz_t(),m.get_mpz_t()))abort();return b;
}
struct Case{
    int a,r,budget;
    mpz_class M,divisor[P/B+1],mult[P/B][R],unit[P/B];
    int path[P/B]={};
    U visits=0,anchors=0,survivors=0;
    int top=0;
    Case(int aa,int rr,int w):a(aa),r(rr),budget(w){
        M=power3(r+1+P);
        mpz_class g=-2;
        for(int i=0;i<r;i++)g=(g*g*g)%M;
        g=(g+M)%M;
        for(int j=0;j<P;j+=B){
            int b=j/B;
            divisor[b]=power3(r+1+j);
            unit[b]=(g-1)/divisor[b];
            assert(g==unit[b]*divisor[b]+1 && mpz_fdiv_ui(unit[b].get_mpz_t(),3)==2);
            mult[b][H]=1;
            
            for(int u=1;u<R;u++){
                mult[b][H+u]=(mult[b][H+u-1]*g)%M;
                
            }
            for(int i=0;i<B;i++)g=(g*g*g)%M;
        }
    }
    void report(){
        survivors++;
        fprintf(stderr,"SURVIVOR a=%d r=%d\n",a,r);
    }
    // Between exact residues, use a linear congruence for up to K digits.
    void walk(const mpz_class &y,int start,int b,int left,int w,U z,U s,const List *row){
        visits++;
        if(!left || (b>start && (w>=6 || r+1+B*start<25))){
            if(b==P/B){report();return;}
            mpz_class y1=y;
            for(int i=start;i<b;i++) if(path[i]) y1=(y1*mult[i][H+path[i]])%M;
            anchor(y1,b,w);return;
        }
        if(!w){
            while(left>=2){
                if(!clean[z%(R*R)])return;
                z/=R*R;left-=2;
            }
            if(left && !clean[z%R])return;
            for(int i=b;i<b+left;i++)path[i]=0;
            // The loop used up zero blocks too. Reset all skipped blocks.
            int end=start+min({K/B,(r+1+B*start)/B,P/B-start});
            for(int i=b;i<end;i++)path[i]=0;
            walk(y,start,end,0,0,0,s,row);return;
        }
        for(const Move* p=row[z%R].x;p->w<=w;p++){
            U q=(z+bias+s*U(p->d))/R;
            if(p->w==w && left>=3 && !clean[q%(R*R)])continue;
            path[b]=p->d;
            walk(y,start,b+1,left-1,w-p->w,q,s,row);
        }
    }
    int best=95;
    mpz_class witness=0;
    void inspect(const mpz_class &y, int b, int w) {
        if(b==P/B){report();return;}
        mpz_class q=y/divisor[b];
        int hit=b*B;
        while(hit<P && mpz_fdiv_ui(q.get_mpz_t(),3)!=2){q/=3; ++hit;}
        if(hit==P){report();return;}
        if(hit+1>best){
            best=hit+1;
            witness=0;
            for(int j=b-1;j>=0;--j) witness=witness*R+path[j];
            witness=witness*power3(r)+a;
            if(w%2) witness+=power3(r+P);
        }
        if(w==0) return;
        for(int d=0;d<R;d++) if(wt(d)<=w){
            path[b]=d;
            auto yy=mpz_class((y*mult[b][d])%M);
            auto qq=mpz_class(yy/divisor[b]);
            int pos=b*B;
            while(pos<b*B+B && mpz_fdiv_ui(qq.get_mpz_t(),3)!=2) {qq/=3; ++pos;}
            if(pos==b*B+B) inspect(yy,b+1,w-wt(d));
            else if(pos+1>best){
                best=pos+1;
                witness=0;
                for(int j=b;j>=0;--j) witness=witness*R+path[j];
                witness=witness*power3(r)+a;
                if((w-wt(d))%2) witness+=power3(r+P);
            }
        }
    }
    void anchor(const mpz_class &y,int b,int w){
        if(b*B>=60){inspect(y,b,w);return;}
        anchors++;
        top=max(top,b*B);
        if(b==P/B){report();return;}
        mpz_class q=y/divisor[b];
        U z=mpz_fdiv_ui(q.get_mpz_t(),pow3(K));
        mpz_class t=y*unit[b];
        U s=mpz_fdiv_ui(t.get_mpz_t(),pow3(K));
        int len=min({K/B,(r+1+b*B)/B,P/B-b});
        assert(len>0 && s%3==2);
        walk(y,b,b,len,w,z,s,tab[s%R]);
    }
    void run(){
        mpz_class base=1;
        for(int i=0;i<abs(a);i++)base*=-2;
        if(a<0)base=inverse(base,M);
        for(int d=0;d<R;d++) if(d%3) {
            path[0]=d; int cost = a<0 ? 2*r - wt(-a-1) + wt(d-1) : wt(a) + wt(d);
            if(cost>budget) continue;
            mpz_class y=base*mult[0][H+d]%M;
            mpz_class q=y/divisor[0];
            if(clean[mpz_fdiv_ui(q.get_mpz_t(),R)])anchor(y,1,budget-cost);
        }
    }
};
int main(int argc,char**argv){
    int W=argc>1?atoi(argv[1]):18;
    assert(0<=W && W<=22);
    init();
    vector<pair<int,int>> jobs;
    for(int a:{0,-1,-3,2,8})for(int r=(a==-1||a==8?3:2);r<=(a<0 ? (W+wt(-a-1))/2 : P-1);r++){
        if(argc>2 && a!=atoi(argv[2]))continue;
        if(argc>3 && r<atoi(argv[3]))continue;
        if(argc>4 && r>atoi(argv[4]))continue;
        jobs.emplace_back(a,r);
    }
    U count=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:count)
    for(size_t i=0;i<jobs.size();i++){
        auto [a,r]=jobs[i];
        double t=omp_get_wtime();
        Case c(a,r,W);c.run();count+=c.survivors;
        #pragma omp critical
        {
            gmp_printf("%d %d %d %lu %lu %d %lu %d %Zd\n",W,a,r,c.visits,c.anchors,c.top,c.survivors,c.best,c.witness.get_mpz_t());
            fflush(stdout);
        }
    }
    return count || jobs.empty() ? 1:0;
}
