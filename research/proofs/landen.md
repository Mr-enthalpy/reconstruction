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

## 椭圆积分与递推的识别

令 $P(a,b)=\int_0^\infty ((x^2+a^2)(x^2+b^2))^{-1/2}\,dx$，本节积分参数 $a,b>0$。它们与区间端点分开使用。先证[可积性和齐次性](Passive/GaussPeriod.lean)，由[实变量代换](Passive/GaussMap.lean) $y=(x-ab/x)/2$ 得
$$
P(a,b)=P((a+b)/2,\sqrt{ab}).
$$
事实上 $y$ 从正半轴一一覆盖实轴，有
$$
y^2+((a+b)/2)^2=\frac{(x^2+a^2)(x^2+b^2)}{4x^2},\qquad
y^2+ab=\frac{(x^2+ab)^2}{4x^2}.
$$
[雅可比](Passive/GaussJacobian.lean)抵消第二式的分子，余下的 2 与[偶性](Passive/GaussEven.lean)产生的 2 抵消。[均值定理](Passive/GaussMean.lean)与经典 [Gauss 和 Landen 变换](https://dlmf.nist.gov/19.8)一致。这里对实正参数直接证明。

置 $k=(1-r)/(1+r)$，$u=2\sqrt r/(1+r)$，$k^2+u^2=1$。均值定理与齐次性给出
$$
P(1,r)=\frac2{1+r}P(1,u),\qquad P(1,k)=(1+r)P(1,\sqrt{1-r^2}).
$$
从 $r$ 折叠到 $s^2$ 时，新的 $(k,u)$ 恰为 $(\sqrt{1-r^2},r)$。代入[两个变换](Passive/GaussDouble.lean)，$W(r)=\pi P(1,u)/P(1,k)$ 恰好翻倍。

**仅需有界余差。** 写 $f_b$ 为 $P(1,b)$ 的被积函数。对 $0<b<1$，$x\ge0$，[逐点比较](Passive/GaussComparison.lean)给出
$$
0\le f_b(x)-\frac1{(x+1)(x+b)}\le
\frac1{1+x^2}+\frac b{x^2+b^2}.
$$
中间的有理函数积分为 $-\log b/(1-b)$。又 $-b\log b\le1-b$，故[积分界](Passive/GaussLog.lean)为 $-\log b\le P(1,b)\le-\log b+1+\pi$。利用 $\pi/2\le P(1,k)\le\pi/(2k)$ 及 $1-k\le u$，得到[比值界](Passive/GaussRatio.lean)
$$
-\log r-2\log 2-2\le W(r)\le-\log r+2+2\pi .
$$
[递推唯一性](Passive/LandenRatio.lean)随即给出 $V(r)=W(r)$，无需预设平衡密度或椭圆积分端点展开。

## 回到式 (30)

[余切代换](Passive/GaussAngle.lean)把 $P(1,u)$ 化为原文的模数约定 $K(k)=\int_0^{\pi/2}(1-k^2\sin^2\theta)^{-1/2}d\theta$。对 $k\in[0,1)$ 同时检查积分存在且严格为正。恢复区间端点后 $k=C(a)/C(b)=e^{-2D}$，其中 $C(x)=(1+x)/(1-x)$，$D=\tfrac12\log C(b)-\tfrac12\log C(a)$。

记 $\psi_\eta(x)=x-\eta x^3+\eta^2(2x+x^5)$，$D_\eta$ 为把端点换成 $\psi_\eta((1+\ell\eta)x)$ 后的同一双曲长度。对 $0\le a<b\le1/4$、$0\le\ell\le1$、$0\le\eta\le1/64$，[式 (30) 的 Lean 版本](Passive/LandenClosed.lean)为
$$
\left|Q_{\eta,\ell}(\infty)-
\frac{\pi K(e^{-2D_\eta})}{K(\sqrt{1-e^{-4D_\eta}})}\right|\le3649\eta^3 .
$$
这是[条件椭圆能量](ellipse.md)的显式余项，未使用设备标定。它本身并未证明受限读数比例下的平台起点。

[独立复算](verify_landen.py)用有理数验证 4356 对折叠点，包括 132 对重合点和 132 对反射点。另以 180 位工作精度对 28 组半径核对椭圆积分倍变换，最小半径 $10^{-49}$，最大绝对差约 $7.06\times10^{-86}$。复算程序使用参数约定，向函数传入模数的平方。

## 平衡测度的 Poisson 峰值

设 $0\le a<b\le1/2$，$r=(b-a)/(1-ab)\le1/3$，$A=C(a), B=C(b)$。对圆盘 Green 能量的**任一**极小概率测度 $\mu$，[峰值定理](Passive/CayleyPeak.lean)给出
$$
M_{a,b}=\int C(x)\,d\mu(x)=\frac{\pi B}{2K(\sqrt{1-(A/B)^2})}.
$$
对非负实轴上的点源，Poisson 核 $(1-x^2)/(1-2x\cos\theta+x^2)$ 同时在零角取得最大值 $C(x)$。因此这个线性统计量正是整条扫掠密度的峰高。这里给出不依赖显式平衡密度的证明。

**先证峰高唯一。** 把区间平移到 $[0,r]$，相应的 $C$ 坐标除以 $A$。在 $1\le X=C(x)\le 2$ 上取变形 $X_e=X(1+e(X^2-1))$，$|e|\le1/64$。距离 $|X-Y|/(X+Y)$ 乘上的因子是
$$
\frac{1+e(X^2+XY+Y^2-1)}{1+e(X^2-XY+Y^2-1)} .
$$
分子和分母的一阶项相减只留下 $2XY$。[截断估计](Passive/CayleyCost.lean)把新核的第 $n$ 层用旧核第 $n+1$ 层减 $2eXY$ 再加 $288e^2$ 控制，包含重合点。对任一极小者积分得到[试验界](Passive/CayleyMoment.lean) $V_e\le V-2e M_\mu^2+288e^2$。变形固定左端，正负变形的右端坐标乘积至多为原坐标平方，故[中点比较](Passive/CayleyPath.lean)给出 $2V\le V_e+V_{-e}$。对两个极小者分别取正负变形，则 $M_\mu^2-M_\nu^2\le288 e$ 对任意小正 $e$ 成立。交换两者并用峰高为正，得到[唯一性](Passive/CayleyUnique.lean)。无需先证明整个测度唯一。

**再对峰高折叠。** 记 $M(r)=M_{0,r}$。反射保持极小性，且 $C(Tx)=C(r)/C(x)$，故倒数矩为 $M(r)/C(r)$。取对称极小者，折叠后仍极小。对[逐点恒等式](Passive/CayleyDual.lean)
$$
(1-r)(C(x)+C(Tx))=2/C(F(x))
$$
积分得到 $M(s^2)=C(s^2)(1-r)M(r)$。结合前面的互补周期变换，[不变量](Passive/CayleyRecur.lean)为 $M(r)kP(1,k)$。它与 $\pi/2$ 相差至多 $2\pi r$，而 $s^2\le r/2$，所以[反复折叠](Passive/CayleyInvariant.lean)迫使它恒等于 $\pi/2$。乘回 $A$ 即得结论。

[独立复算](verify_landen.py)由原对数能量的离散极小化取权重，六个区间各用 24、48 个节点直接平均 $C$，与闭式最大绝对差约 $4.45\times10^{-16}$。含 $r=1/3$ 及宽度 $0.001$ 的区间。该数值只检验实现。
