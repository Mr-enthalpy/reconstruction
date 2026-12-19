# 定理 12 的平台前严格性

在[纯错位模型](../normal-energy/README.md)的条件下，固定 $0\le a<b\le1/4$。以 $\rho=d/k$ 为横轴，写 $q(\rho)=\mathrm{Long.Q}(a,b,1/\rho)$，$M$ 为[精确起点](onset.md)，$V$ 为平台高度。对任意有限的 $1\le r<s$，

$$
 q(r)=q(s)\quad\Longleftrightarrow\quad M\le r .
$$

若 $r<M$ 则 $q(r)>q(s)$，包括 $r=1$。Lean 入口为 [strict_before、equation2_strict 和 same_exponent](Passive/MonicStrict.lean)。证明只用单项指数与受限能量的导数关系和有限维行列式，无需确定自由边界。

## 在谱中保留相同数量的项

记 $G_n$ 为反正弦概率下 $1,-t,\ldots,(-t)^{n-1}$ 的 Gram 阵，$D_n(z)=\det(I+zG_n)$，$z>0$，$D_0=1$。则

$$
 \frac{D_{n+1}(z)}{D_n(z)}=
 \min_{p(X)=X^n+\cdots}\left(\|\operatorname{coef}p\|_2^2+
 z\int p(-t)^2\,d\omega(t)\right).
$$

[正定矩阵的末坐标约束](Passive/MonicMinimum.lean)给出逆阵末对角元的倒数，余子式正好是[前一阶主子阵](Passive/MonicGram.lean)的行列式。将极小多项式[乘以 $X$](Passive/MonicShift.lean)，系数范数保持，积分不增。因此 $\log D_n$ 的一阶差分单调不增。

令 $T_n(k)$ 是最大的 $k$ 个特征值的对数和。对一切 $z>0$，$T_n(k)+k\log z\le\log D_n(z)$。取第 $k+1$ 大特征值的倒数为 $z$，若 $k=n$ 则取末项倒数，每个因子的对数误差至多为 $\log 2$。对 $n,n+m,n+2m$ 三个窗口沿用**中间窗口**选出的同一个 $z$，两侧用下界，中间用上界，[消去参数](Passive/MonicConcave.lean)得到

$$
 T_n(k)+T_{n+2m}(k)\le 2T_{n+m}(k)+2(n+m)\log 2.
$$

这一步保留了误差，未断言有限窗口下部分积严格对数凹。[取极限](Passive/MonicEnergy.lean)时令 $n=\lfloor rk\rfloor+2$，$m=\lfloor wk\rfloor$。除以 $k^2$，由式 (6) 及 $J(r)=r^2 F(1/r)$ 得

$$
 2J(r+w)\le J(r)+J(r+2w)\qquad(r\ge1,\ w\ge0).
$$

## 排除平台上方的平段

假设 $q(r)=q(s)=C>V$。单调性给出中间恒值。[导数公式与中值定理](Passive/MonicSlope.lean)给出 $F(t)-Ct^2$ 在 $[1/s,1/r)$ 恒为 $D$。它在 $1/M$ 的值为 $(V-C)/M^2<0$，到 $1/s$ 为止导数 $2t(q(1/t)-C)\le0$，故 $D<0$。于是 $J(y)=C+Dy^2$ 在 $(r,s]$ 严格凹，与上式矛盾。只用内部子区间即可，避开了在 $t=1$ 求导。平台上的等号由原起点定理给出。

[数值复核](verify_monic.py)对 $[0,1/4]$ 以二项式计算各阶矩，用独立线性方程核对 68 个极小值，并检验 588 组三窗口及谱界。脚本只检查有限例子。
