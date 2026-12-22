// Checker for one red/blue colouring of [1,N].
// colour code 2 = excluded from both equations (restricted universe).
// stdin: k l N M, then N chars '0'/'1' (1 = red) for 1..N.
// stdout: up to M lines "R y x1..xk" (red solutions of x1+..+xk=y)
//         and up to M lines "B y x1..xl" (blue solutions of sum 1/xi = 1/y).
// Blue search: sorted x1<=..<=xl, Egyptian-fraction bounds for the first l-2
// terms, the last two terms by a hash table of blue pair sums.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef __int128 i128;
int k, l, N, M; vector<int> col; // col[i]=1 red
vector<string> out;
unordered_map<u64, pair<int,int>> pairs; // key num<<32|den -> (a,b)
unordered_map<u64, array<int,3>> triples; bool useT=false; // 1/a+1/b+1/c, keeps largest smallest element
long long budget = 4000000000LL, steps = 0;
int blueFound = 0; vector<int> acc;
static u64 g64(u64 a, u64 b){ while(b){u64 t=a%b;a=b;b=t;} return a; }
bool rec(u64 p, u64 q, int t, int lo, int y){
  // need t terms >= lo, blue, summing to p/q (reduced)
  if(++steps > budget) return false;
  if((i128)p*N < (i128)t*q) return false; // t terms each >= 1/N
  if(t==3 && useT){
    if(q >= (1ULL<<40) || p >= (1ULL<<24)) return false;
    auto it = triples.find((p<<40)|q);
    if(it==triples.end()) return false;
    auto tr=it->second; if(tr[0]<lo) return false;
    string s="B "+to_string(y); for(int v:acc) s+=" "+to_string(v); s+=" "+to_string(tr[0])+" "+to_string(tr[1])+" "+to_string(tr[2]); out.push_back(s);
    return true;
  }
  if(t==2){
    if(q > (u64)N*N) return false;
    auto it = pairs.find((p<<32)|q);
    if(it==pairs.end()) return false;
    int a=it->second.first,b=it->second.second;
    if(a<lo) return false; // table keeps the largest smaller element
    { string s="B "+to_string(y); for(int v:acc) s+=" "+to_string(v); s+=" "+to_string(a)+" "+to_string(b); out.push_back(s); }
    return true;
  }
  u64 a = max<u64>(lo, (q+p-1)/p); u64 b = min<u64>(N, (u64)t*q/p);
  for(u64 x=a; x<=b; x++){
    if(col[x]) continue;
    i128 np=(i128)p*x-q; if(np<=0) continue; i128 nq=(i128)q*x;
    u64 g=g64((u64)np,(u64)nq); // fits: nq <= q*N
    acc.push_back((int)x);
    bool r = rec((u64)(np/g),(u64)(nq/g),t-1,(int)x,y);
    acc.pop_back();
    if(r) return true;
  }
  return false;
}
int main(int argc, char** argv){
  if(argc>1) budget = atoll(argv[1]);
  if(scanf("%d %d %d %d",&k,&l,&N,&M)!=4) return 1;
  col.assign(N+2,0); char buf[8];
  for(int i=1;i<=N;i++){ int c; if(scanf("%1d",&c)!=1) return 1; col[i]=c; }
  // red: exactly-j sums bitsets
  int W=(N+64)/64; vector<vector<u64>> reach(k+1, vector<u64>(W,0)); reach[0][0]=1;
  vector<int> R; for(int i=1;i<=N;i++) if(col[i]==1) R.push_back(i);
  for(int j=1;j<=k;j++){
    auto &cur=reach[j]; auto &pr=reach[j-1];
    for(int r:R){ int ws=r/64, bs=r%64;
      for(int w=W-1; w>=ws; w--){ u64 v = pr[w-ws]<<bs; if(bs && w-ws-1>=0) v |= pr[w-ws-1]>>(64-bs); cur[w]|=v; } }
  }
  auto has=[&](int j,int s){ return s>=0 && (reach[j][s/64]>>(s%64))&1ULL; };
  int nr=0;
  for(int y=N;y>=1 && nr<M;y--){ if(col[y]!=1||!has(k,y)) continue;
    vector<int> xs; int s=y;
    for(int j=k;j>=1;j--){ for(int t=R.size()-1;t>=0;t--){ int r=R[t]; if(r<=s && has(j-1,s-r)){ xs.push_back(r); s-=r; break; } } }
    string str="R "+to_string(y); for(int v:xs) str+=" "+to_string(v); out.push_back(str); nr++; }
  // blue pair table
  vector<int> B; for(int i=1;i<=N;i++) if(!col[i]) B.push_back(i);
  pairs.reserve(B.size()*B.size());
  for(size_t i=0;i<B.size();i++) for(size_t j=i;j<B.size();j++){ u64 a=B[i],b=B[j]; u64 nu=a+b,de=a*b,g=g64(nu,de); nu/=g; de/=g;
      u64 key=(nu<<32)|de; auto it=pairs.find(key); if(it==pairs.end()) pairs[key]={(int)a,(int)b}; else if((int)a>it->second.first) it->second={(int)a,(int)b}; }
  // pairs keeps the representation with the largest smaller element
  if(l>=6 && B.size()<=420){ useT=true; triples.reserve(B.size()*B.size()*B.size()/5);
    for(size_t i=0;i<B.size();i++) for(size_t j=i;j<B.size();j++) for(size_t h=j;h<B.size();h++){
      u64 a=B[i],b=B[j],c=B[h]; u64 nu=a*b+a*c+b*c, de=a*b*c, g=g64(nu,de); nu/=g; de/=g;
      u64 key=(nu<<40)|de; auto it=triples.find(key);
      if(it==triples.end()) triples[key]={(int)a,(int)b,(int)c}; else if((int)a>it->second[0]) it->second={(int)a,(int)b,(int)c}; } }
  bool hitb=false; for(int y:B){ if(blueFound>=M) break; acc.clear(); if(rec(1,(u64)y,l,y+1,y)) blueFound++; if(steps>budget){ hitb=true; break; } }
  for(auto &s:out) puts(s.c_str());
  if(hitb) puts("X budget");
  fprintf(stderr,"steps %lld\n",steps);
}
