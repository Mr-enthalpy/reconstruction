# 定理 12 的平台左侧二次项

[式 (2)](../normal-energy/README.md) 最后一行的 Lean 入口是 [equation2_quadratic](Passive/RimQuadratic.lean)。给定 $0\le a<b\le1/4$，写 $Y(t)=(1+t)/(1-t)$，$A=Y(a), B=Y(b)$，$M=\rho_*$，$V=Q_\infty$。以下 $Q$ 用原文的长度比，即 Lean 中的 $\mathrm{Long.Q}(a,b,1/\rho)$。已证

$$
\lim_{\rho\uparrow M}\frac{Q(\rho)-V}{(M-\rho)^2}
=\frac1{A^2+B^2-2}.
$$

$[0,1/4]$ 上恰为 $9/16$。这是固定区间下的指数曲线结论。先取阵列和读数数目趋向无穷的极限，才有这条曲线。定理没有给出直接从一张图像读出 $M$ 的方法。

## 用两个势的互易性比较指数

沿用[两次扫掠](sweep.md)。记 $\sigma$ 为 $[0,\pi]$ 上均匀概率，$t$ 为区间的余弦参数，$x=\cos\theta$ 为圆周坐标。$p_u$ 是区间角密度，$q_u$ 是扫掠中保留的圆周概率密度。二者都相对于 $\sigma$，$q_u$ 与原文的自由圆质量密度之和为常数 $\rho(u)$。写

$$
 R_u(t)=\frac{1+t}{\sqrt{1-2tu+t^2}},\qquad
 \rho(u)=\int R_u(t)p_u\,d\sigma .
$$

定义 $L(t,s)=\log|t-s|$，$C(t,x)=\tfrac12\log(1-2tx+t^2)$，$S(x,y)=\tfrac12\log(2|x-y|)$。用核表示对第二坐标的积分。对数采用正号，[两侧势](Passive/RimFields.lean)满足

$$
 Lp_u=Cq_u+b_u,\qquad
 H_u=C^\top p_u-Sq_u\le L_u,\qquad H_u=L_u\ \ (x\le u).
$$

圆周势均值为零。$H_1=0$。$L_u$ 是圆弧上的常数，即原文的 $-V_C$。由[整数比例上的势差识别](Passive/RimIdentify.lean)，对匹配 $k,m>0$ 的扫掠解有 $Q(1+m/k)=L_u-b_u$。区间上的 $\rho$ 连续严格递增，逆映射在像上连续。用 $\lfloor(\rho-1)k\rfloor+1$ 选取 $m$，结合[势差连续性](Passive/RimContinuity.lean)，得 $Q(\rho(u))=L_u-b_u$，这里取 $0<u<1$ 即够用。选足够大的整数比例给出 $-b_1=V$。

两个对数核虽有对角奇点，截面平均均为常数，且有统一上界。[减去上界再应用 Fubini](Passive/RimPairing.lean)可证它们对乘积测度绝对可积。分别交换 $L,S$ 两个变量，得到

$$
 b_u-b_v=\int q_v H_u\,d\sigma-\int q_u H_v\,d\sigma .
$$

因此取 $v=1$，[指数差恰为缺口上的加权积分](Passive/RimReciprocity.lean)，

$$
 Q(\rho(u))-V=\int q_1 (L_u-H_u)\,d\sigma,\qquad
 L_u=\int(L_u-H_u)\,d\sigma .
$$

完整圆周上保留核等于 $(1-t^2)/(1-2tx+t^2)$。其在 $x=1$ 的峰值为 $Y(t)$，故 $0\le \rho(1)-q_1(x)\le2(1-x)$。非负差 $L_u-H_u$ 仅在 $x>u$ 才可能非零。由此得到[有限开口的双边界](Passive/RimDeficit.lean)

$$
 (\rho(1)-2(1-u)) L_u\le Q(\rho(u))-V\le \rho(1)L_u .
$$

## 圆弧高度与质量的不同阶数

置 $h=1-u$。高度是下式关于 $p_u\,d\sigma$ 的平均，

$$
 W_t(u)=\log\frac{1+t+\sqrt{1-2tu+t^2}}2
       +\frac{R_u(t)-1}{2}\log\frac{1+u}{2}.
$$

[导数的两项恰好抵消](Passive/RimHeight.lean)，留下
$W_t'(u)=\tfrac12 R'_u(t)\log((1+u)/2)$。由于 $W_t(1)=0$，与 $(1-u)^2$ 用柯西中值定理，得到
$W_t(u)/h^2\to R'_1(t)/8$，且 $0\le W_t(u)/h^2\le1$ 对 $0\le u<1$ 成立。令

$$
 c=\int R'_1(t)p_1\,d\sigma
 =\int\frac{Y(t)^3-Y(t)}4 p_1\,d\sigma .
$$

[高度极限](Passive/RimApproach.lean)为 $L_u/h^2\to c/8$。质量差还需控制 $p_u$ 对弧端的响应。保留核为

$$
 \lambda_u(t,x)=R_u(t)\left(1-
 \frac{2t\sqrt{(1-x)(u-x)_+}}{1-2tx+t^2}\right).
$$

[核的导数](Passive/RimTangent.lean)在 $u=1$、每个 $x<1$ 处为零，且 $|\lambda_1-\lambda_u|\le3h$。$x=1$ 是零测集。[两次支配收敛](Passive/RimVariation.lean)与[转移核的收缩估计](Passive/RimResponse.lean)给出 $\|p_u-p_1\|_1=o(h)$。于是[质量极限](Passive/RimMass.lean)为 $(\rho(1)-\rho(u))/h\to c>0$。与上面的双边界合并，二次系数就是 $\rho(1)/(8c)$。

## 固定两端的五次变形

[Poisson 积分](Passive/RimPoisson.lean)给出 $Cq_1$ 等于 $\log(1-ts)$ 对区间概率的积分。由区间势恒等式，完整圆盘 Green 势等于 $-b_1=V$。对数截断只会减小非对角值，角密度不给单点质量，故[每阶截断能量均不超过最小值](Passive/RimMinimum.lean)。现在可用已证的峰高定理，得到 $\rho(1)=M$。

求 $c$ 可以绕开显式平衡密度。对上端点至多 $1/3$ 的任一区间及其任一圆盘能量极小概率 $\mu$，在 Cayley 坐标中施加

$$
 T_e(y)=y\left[1+\frac{e}{8}(y^2-A^2)(y^2-B^2)\right],\qquad |e|\le1/64.
$$

[五次多项式](Passive/CayleyQuintic.lean)固定两端并严格递增。将 $T_e(x)\pm T_e(y)$ 分别提出 $x\pm y$，得到的两个因子皆形如 $1+e\alpha$，$|\alpha|\le12$。用[截断核对数界](Passive/CayleyCost.lean)比较新核第 $n$ 阶与原核第 $n+1$ 阶，得到一致上界

$$
 K_n(T_e(x),T_e(y))-K_{n+1}(x,y)
 \le -\frac e4 xy(x^2+y^2-A^2-B^2)+288e^2 .
$$

多一阶截断保证该式在对角线上也成立。将[变形后的概率](Passive/CayleyFixed.lean)作为竞争者，正负两个方向都不能改进最小值，故[线性项积分为零](Passive/CayleyStationary.lean)。写 $m_j=\int y^j d\mu$，利用 $m_1>0$ 得

$$
 2m_3=(A^2+B^2)m_1 .
$$

[三阶矩恒等式](Passive/CayleyThird.lean)适用于所有极小者。代入扫掠概率得 $8c=M(A^2+B^2-2)$。[最后一步](Passive/RimQuadratic.lean)把趋向 $M$ 的任意左侧实数序列提升为弧端序列，因而极限没有有理比例限制。

[独立复算](verify_rim.py)用弧外势差闭式积分，与原始两端势的数值差比较，并检查三阶矩、双边界及五个区间的二次项。浮点核对仅用于检查公式和符号。
