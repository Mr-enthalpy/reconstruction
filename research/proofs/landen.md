# 式 (30) 的实变量证明

沿用[变分证明](variation.md)的圆盘能量 $V(I)$。这里只处理单个实区间及式 (27) 给出的条件能量。对 $I=[a,b]\subset[0,1/2]$，$a<b$，记 $r=(b-a)/(1-ab)$。由[等距变换](Passive/OvalRim.lean)，$V(I)=V([0,r])$，简记为 $V(r)$。

## 折叠精确翻倍

取 $T(x)=(r-x)/(1-rx)$，令 $s$ 为其不动点。则 $0<s\le r$，$r=2s/(1+s^2)$。定义 $F(x)=xT(x)$。[折叠定理](Passive/LandenEnergy.lean)为
$$
V(s^2)=2V(r).
$$

**最优分布的对称性。** $T$ 是反序的[圆盘等距映射](Passive/LandenReflect.lean)。将任一最优分布的分位数 $q(u)$ 与 $T(q(1-u))$ 在双曲坐标下逐点取中点。[均匀参数反射](Passive/LandenUniform.lean)保持均匀律。[分位数中点界](Passive/OvalConvex.lean)保证新分布的每层截断能量都不超过 $V(r)$。所得分位数满足 $z(1-u)=T(z(u))$，所以得到一个[对称极小概率](Passive/LandenEven.lean)，不要求先证明唯一性。

**双向推送。** $s^2-F(x)=(s-x)^2/(1-rx)$，$F\circ T=F$。由[单调分支](Passive/LandenBranch.lean)，$F$ 将 $[0,s]$ 双射到 $[0,s^2]$。任意折叠后的概率均能经此分支拉回，再与反射等权混合，给出一个[对称原像](Passive/LandenLift.lean)。

设 $d(x,y)=|x-y|/(1-xy)$，由[精确通分](Passive/LandenProduct.lean)
$$
d(F(x),F(y))=d(x,y)d(x,T(y)).
$$
写右侧两因子为 $p,q$，$t=e^{-n}$。即使 $x=y$ 或 $x=T(y)$，仍有
$$
\max(t^2,pq)\le\max(t,p)\max(t,q)\le\max(t,pq).
$$
[取负对数](Passive/LandenCaps.lean)并对任意对称概率 $\mu$ 的乘积积分，得到
$$
E_n(F_\#\mu)\le 2 E_n(\mu)\le E_{2n}(F_\#\mu).
$$
对左式取对称最优分布，对右式取折叠后最优分布的对称原像，即得等式。这里没有把截断核直接当作可加的未截断核。

**递推的唯一性。** [能量界](Passive/LandenLog.lean)给出 $0\le V(r)+\log r\le V(1/2)+\log 2$。下界来自两点距离至多为 $r$，上界把固定参考区间上的分布推至 $x\mapsto rx$。任何满足同一翻倍递推且与 $-\log r$ 之差一致有界的量都等于 $V(r)$，因为迭代 $n$ 次后两者的误差乘以 $2^n$ 而仍有统一界。
