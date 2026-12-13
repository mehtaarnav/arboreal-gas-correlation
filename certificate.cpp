// Independent finite certificate. Partitions represented as sets of vertex-bitmask blocks.
// Explicit coefficient vector per profile, all integer arithmetic with overflow checks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using I=int64_t; using U=uint64_t;
I addmul(I a,I b,I c){__int128 z=(__int128)a+(__int128)b*c;if(z<INT64_MIN||z>INT64_MAX)throw overflow_error("coefficient overflow");return (I)z;}
struct Part{vector<int> blocks;};
int m,L,pn,base; U stride; vector<Part> parts; map<vector<int>,int> part_id; vector<vector<int>> jump;
void generate(int remain,vector<int> blocks){if(!remain){sort(blocks.begin(),blocks.end());part_id[blocks]=parts.size();parts.push_back({blocks});return;}int bit=remain&-remain;for(int block=remain;block;block=(block-1)&remain)if(block&bit){auto b=blocks;b.push_back(block);generate(remain^block,b);}}
int attach(const vector<int>& blocks,int subset){vector<int> v;int merged=0;for(int block:blocks){int meet=block&subset;if(!meet)v.push_back(block);else{if(meet&(meet-1))return -1;merged|=block;}}if(merged)v.push_back(merged);sort(v.begin(),v.end());return part_id.at(v);}
int pop(int x){return __builtin_popcount((unsigned)x);}
U row_code(int mask){U key=0,f=1;for(int i=1;i<m;i++,f*=base)if(mask&(1<<i))key+=f;return key;}
int col_code(int mask){return pop(mask&~1)+(2*m+1)*(mask&1);}
using Poly=unordered_map<U,I>;using DP=vector<Poly>;
struct Arc{int to; U row; I count;};
struct Profile{int a,b,cost;vector<pair<int,int>> choices;vector<vector<Arc>> arcs;};vector<Profile> profiles;
vector<vector<pair<U,I>>> terminal;
void prepare(){generate((1<<m)-1,{});pn=parts.size();assert(pn==(m==4?15:52));jump.assign(pn,vector<int>(L));for(int p=0;p<pn;p++)for(int s=0;s<L;s++)jump[p][s]=attach(parts[p].blocks,s);
  for(int a=0;a<=2*(m-1);a++)for(int b=0;b<=2;b++)if(a+b>=2){Profile x{a,b,max(1,a+b-2),{},vector<vector<Arc>>(pn*pn)};for(int s=0;s<L;s++)for(int t=0;t<L;t++)if(pop(s&~1)+pop(t&~1)==a && (s&1)+(t&1)==b && max(pop(s),pop(t))>=2)x.choices.push_back({s,t});if(x.choices.empty())continue;for(int p=0;p<pn;p++)for(int q=0;q<pn;q++){map<pair<int,U>,I> acc;for(auto[s,t]:x.choices){int u=jump[p][s],v=jump[q][t];if(u>=0&&v>=0)++acc[{u*pn+v,row_code(s)+row_code(t)}];}for(auto[k,c]:acc)x.arcs[p*pn+q].push_back({k.first,k.second,c});}profiles.push_back(move(x));}
  // Mark e=(0,0), f=(1,1); column 1 ordinary activities are independent.
  const U C=(2*m+1)*3;vector<array<map<U,I>,4>> ends(pn);for(int p=0;p<pn;p++)for(int s=0;s<L;s++){int u=jump[p][s];if(u<0)continue;for(int t=0;t<L;t++)if(jump[u][t]>=0){int cls=(s&1)+((t&2)?2:0);int a=s&~1,b=t&~2;U extra=0,fac=1;for(int i=2;i<m;i++,fac*=3)if(b&(1<<i))extra+=fac; b&=3; U key=row_code(a)+row_code(b)+stride*(col_code(a)+C*col_code(b)+C*C*extra);++ends[p][cls][key];}}
  terminal.resize(pn*pn);for(int p=0;p<pn;p++)for(int q=0;q<pn;q++){map<U,I> h;for(auto[a,x]:ends[p][1])for(auto[b,y]:ends[q][2])h[a+b]=addmul(h[a+b],x,y);for(auto[a,x]:ends[p][0])for(auto[b,y]:ends[q][3])h[a+b]=addmul(h[a+b],-x,y);for(auto[k,c]:h)if(c)terminal[p*pn+q].push_back({k,c});}}
I nodes=0,pos=0,neg=0,zero=0,mx=0;vector<int> path;
void enumerate(const DP& cur,int begin,int remaining){++nodes;Poly coeff;for(int p=0;p<pn*pn;p++)for(auto[a,x]:cur[p])for(auto[b,y]:terminal[p])coeff[a+b]=addmul(coeff[a+b],x,y);for(auto[k,c]:coeff){pos+=c>0;neg+=c<0;zero+=c==0;mx=max(mx,c);}if(path.empty()){const U C=(2*m+1)*3;
U key=1+stride*(1+C*(2*m+1));assert(coeff.at(key)==1);}
  for(int j=begin;j<(int)profiles.size();j++){const auto& pr=profiles[j];if(pr.cost>remaining)continue;DP nxt(pn*pn);bool found=false;for(int p=0;p<pn*pn;p++)if(!cur[p].empty())for(auto[a,x]:cur[p])for(const auto& arc:pr.arcs[p]){auto& c=nxt[arc.to][a+arc.row];c=addmul(c,x,arc.count);found=true;}if(!found)continue;path.push_back(j);enumerate(nxt,j,remaining-pr.cost);path.pop_back();}}
int main(int argc,char**argv){if(argc!=2)return 1;m=atoi(argv[1]);if(m!=4&&m!=5)return 1;L=1<<m;base=4*m+1;stride=1;for(int i=1;i<m;i++)stride*=base;prepare();vector<int> singleton;for(int i=0;i<m;i++)singleton.push_back(1<<i);int start=part_id.at(singleton);DP cur(pn*pn);cur[start*pn+start][0]=1;enumerate(cur,0,2*m-2);cout<<"width="<<m<<" partitions="<<pn<<" profiles="<<profiles.size()<<" nodes="<<nodes<<" positive="<<pos<<" negative="<<neg<<" stored_zero="<<zero<<" max="<<mx<<" four_cycle=1\n";if(neg!=0||pos!=(m==4?30613:1995021)||nodes!=(m==4?1165:5813)||mx!=(m==4?13440:266112000)||zero!=(m==4?115442:5991142))return 2;}
