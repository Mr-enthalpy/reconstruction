# 椭圆 Green 核的递推与通量缩放

对应[定理 14](../normal-energy/satellite.md)的 (26)–(30)。这里固定被动模型 (23)，两路强度已可加，不改变显示状态或观测能力。强度相加本身仍需独立物理证据。

## 参数范围

入射谱比 $t\in[a,b]\subset[0,1/4]$，实际递推自变量却是 $(1+\ell\eta)t$。若 $\ell=1,\eta=1/64,b=1/4$，端点为 $65/256$。为覆盖这个范围，[OvalDomain](Passive/OvalDomain.lean) 将椭圆和实线段的分离界推广至上端点 $1/2$。截断能量存在性可在半尺度区间上构造证书，再将内区间放大两倍。这样只会降低区间自能，交叉项另用分离界。[OvalLaw](Passive/OvalLaw.lean) 的广义谱部分积极限和内部单项极限已对这个扩展范围重证。该扩展本身不改变被动模型允许的原始谱比。

## 用三个实对数控制全部二阶项

下文 $s,t$ 已含通量缩放，$0\le s,t\le65/256$，$0\le\eta\le1/64$。$P_j$ 为
$$
P_0=2,\quad P_1(s)=s,\quad P_{j+2}(s)=sP_{j+1}(s)-\eta P_j(s).
$$
记
$$
H(v)=-\sum_{j\ge1}\frac{v^jP_j(s)P_j(t)}{j(1+\eta^j)},\qquad 0\le v\le1 .
$$
它在 $v=1$ 给出式 (27) 去掉对数奇点后的部分。Lean 从 $j=0$ 求和，零次项按实数除以零的约定恒为零。上述定义不在对角线上赋给奇异核虚假的有限值。

[根界](Passive/OvalRoots.lean)将 $P_j(s)$ 写成 $z^2-sz+\eta=0$ 两根的幂和，两根模至多 $65/256$。实根由非负性及和控制，非实根由模平方 $\eta$ 控制，包括重根。对 $s,t$ 的两组根 $r_i,q_j$，[四因子乘积](Passive/OvalResultant.lean) 可写成
$$
B(v)=\prod_{i,j=1}^2(1-vr_i q_j)
=(1-v^2\eta^2)^2-v(1+v^2\eta^2)st+v^2\eta(s^2+t^2)\ge3/4.
$$
[复对数实部的级数](Passive/OvalLog.lean)与[绝对收敛估计](Passive/OvalKernel.lean)给出
$$
H(v)+H(\eta v)=\log B(v),\qquad |H(v)|\le 2v/7 .
$$
具体地，$(65/256)^2\le1/15$，每个 $j\ge1$ 项的模至多为 $4v/15^j$。递推 $n$ 次得到[精确余项](Passive/OvalThree.lean)
$$
H(1)=\sum_{j=0}^{n-1}(-1)^j\log B(\eta^j)+(-1)^n H(\eta^n).
$$
因此
$$
\boxed{\left|H(1)-\log\frac{B(1)B(\eta^2)}{B(\eta)}\right|\le\frac27\eta^3.}
$$
此界在整个闭方形上一致，无须给两根分别选可微分支。$s=t$、$\eta=0$、判别式为零以及三者同时发生均被覆盖。它是实数截断误差界，浮点实现还需控制对数相减时的舍入误差。

[独立复算](verify_oval_kernel.py)用 78 位十进制数按原二步递推计算 120 项，比较 791 组包含缩放端点、重根及其两侧的等式。测试不参与 Lean 证明。

## 实轴上的二阶变形与最小能量

令 $\psi(s)=s-\eta s^3+\eta^2(2s+s^5)$，并定义
$
L(s,t)=1-\eta(s^2+st+t^2)+\eta^2(2+\sum_{i=0}^4 s^i t^{4-i}).
$
[实轴变形](Passive/OvalDeform.lean)满足 $\psi(s)-\psi(t)=(s-t)L(s,t)$，$L\ge1/2$，$0\le\psi\le1/2$。在对角线上仍直接使用同一个多项式。令 $U=1-\psi(s)\psi(t)$。

[多项式运算](Passive/OvalJet.lean)将 $x=a+\eta b+\eta^2 c+\eta^3 d$ 连同 $|a|+|b|+|c|+|d|$ 的上界一起传递。两个展开相乘时，所有高次项并入余项，界至多相乘。[分子与分母](Passive/OvalBlockJet.lean)分别展开后，在 $B(1)B(\eta^2)L-B(\eta)U$ 的常数、一次和二次项发生精确抵消。两边预算为 $64\cdot11$ 和 $8\cdot26$，因此差的绝对值至多 $912\eta^3$。两边都至少为 $1/4$，对数在此范围 Lipschitz 常数为 4。连同三个对数的余项，[核比较](Passive/OvalCompare.lean)为
$
\left|H(1)-\log(U/L)\right|\le3649\eta^3.
$
这个常数只求统一有效，未做优化。独立复算中非零 $\eta$ 上的最大差除以 $\eta^3$ 约为 0.609，不能据此收紧证明中的常数。

记 $I=[a',b']$ 为缩放后的非退化区间。用所有整数截断高度同时定义能量。对正则部分 $r$，第 $n$ 层核为
$
C_n(s,t)=-\log\max\{e^{-n}, |s-t| e^{-r(s,t)}\}.
$
对角线上 $C_n=n$，其余点是完整核截顶到 $n$。取一份支撑在 $I$ 的概率，要求每层双积分均不超过同一个实数，再在所有这类上界中取下确界。记椭圆级数取 $r=H(1)$ 时为 $V_\eta(I)$，圆盘取 $r(s,t)=\log(1-st)$ 时为 $V_D(I)$。

[截顶比较](Passive/OvalCost.lean)保持核差上界。[区间同胚](Passive/OvalPull.lean)保证概率可双向推送，连续性由一致可和的级数界给出。[下确界比较](Passive/OvalInf.lean)和[有限试验概率](Passive/OvalTrial.lean)给出
$
\boxed{|V_\eta(I)-V_D(\psi(I))|\le3649\eta^3.}
$
本证明只在实区间做变量替换，无需先延拓到整个椭圆。没有假定极小概率对参数可微。[椭圆边界扫掠和广义谱平台](plateau.md)已覆盖读出比例趋零的情形及式 (24) 的法向宽度。

## 从端点变化直接推出能量翻号

令 $0\le a<b\le1/4,\ 0\le\ell\le1$，$c=1+\ell\eta$，
$V(\eta)=V_\eta([ca,cb])$，$0\le\eta\le1/64$。[Family](Passive/OvalFamily.lean) 在域外以零占位，以下各结论均检查参数范围。

[圆盘平移](Passive/OvalRim.lean)把 $[a,b]$ 搬到 $[0,R]$，$R=(b-a)/(1-ab)$，每层截断核都严格保持。写 $v(R)=V_D([0,R])$。[缩放比较](Passive/OvalDilate.lean)证明
$
v(S)+(S-R)\le v(R),\qquad 0<R\le S\le1/2.
$
取 $q=R/S$。在大区间上把两点同时乘 $q$，正则部分不减，奇异部分增长 $-\log q\ge1-q$。比较截断时把小区间的高度从 $n$ 提到 $n+1$，对角线也满足不等式。最后用 $S\le1$。这给出严格的下降幅度，且无需椭圆积分求导。

记 $x_t=\psi_\eta(ct)$，$S=(x_b-x_a)/(1-x_ax_b)$，$D=(1-ab)(1-x_ax_b)\in(0,1]$。[端点展开](Passive/OvalEndpoint.lean)给出
$
D(S-R)=\eta f+\eta^2g+\eta^3d,\qquad |f|+|g|+|d|\le2209.
$
这里 $f=(b-a)(1+ab)(\ell-\ell_*)$，$\ell_*=(a^2+ab+b^2-a^2b^2)/(1+ab)$。用 $u_t=\ell t-t^3$，$w_t=2t+t^5-3\ell t^3$，有
$
g=(w_b-w_a)(1-ab)+(b-a)(aw_b+u_a u_b+w_a b).
$
最后一项 $w_a b$ 表示 $w_a$ 乘 $b$。在 $f=0$ 处，$g$ 等于 [Threshold.second](Passive/Threshold.lean) 的端点差乘 $(1-a^2)(1-b^2)$，因而严格为正。

[能量符号定理](Passive/OvalSign.lean)给出下列充分界，$\eta>0$。

| 通量 | 附加小量条件 | 结论 |
|---|---|---|
| $\ell<\ell_*$ | $12000\eta\le-f$ | $V(\eta)-V(0)\ge-\eta f/2>0$ |
| $\ell>\ell_*$ | $12000\eta\le f$ | $V(\eta)-V(0)\le-\eta f/2<0$ |
| $\ell=\ell_*$ | $12000\eta\le g$ | $V(\eta)-V(0)\le-\eta^2g/2<0$ |

这三个邻域宽度是保守证书。这里已把式 (29) 接到式 (27) 的概率能量变化，[导数公式 (28)](variation.md)和[椭圆积分公式 (30)](landen.md)已另证。谱平台等式另见[独立推导](plateau.md)。[独立复算](verify_oval_kernel.py)同时覆盖 791 组核恒等式和 45 组精确有理数端点检查，含窄区间及阈值两侧 $10^{-8}$ 的通量偏移。

## 等号时的双边阶

[逆向估计](Passive/OvalContract.lean)把大区间推回小区间。同一截断高度下，离开对角线的未截断核增量为
$
\log\frac{1-q^2xy}{q(1-xy)}\le\frac{2(1-q)}q.
$
用 $\log t\le t-1$，清分母后只需 $(1-q)(1-(2+q)xy)\ge0$。对角线上增量为零。因此 $R(v(R)-v(S))\le 2(S-R)$。结合 $D\ge1/2$、$R,S\ge(b-a)/2$ 和统一三阶误差，[orders](Passive/OvalOrder.lean) 证明
$
(b-a)|V(\eta)-V(0)|\le8\eta|f|+18000\eta^2.
$
特别在临界处，若 $12000\eta\le g$，则
$
\boxed{0<g,\qquad \tfrac12g\eta^2\le V(0)-V(\eta)\le\frac{18000}{b-a}\eta^2.}
$
这证明固定非退化区间上的精确阶，并推出临界处右导数为零。上下界没有给出二次项的极限系数。

## 固定正副路下的唯一翻号点

[原文 (29)](../normal-energy/satellite.md) 给出零强度处的一阶变化阈值。现在固定 $\eta>0$，直接比较 $V_{\ell}(\eta)$ 与 $V(0)$。令 $K=(b-a)(1+ab)$，$G=g(\ell_*)>0$。以下结论仅用级数 (27) 的实区间概率能量。

**有限强度定理。** 在 $0<\eta\le 1/64$ 内，对任意 $0\le x\le y\le1$，
$
\eta(y-x)/4\le V_x(\eta)-V_y(\eta)\le3\eta(y-x).
$
若另有 $12000\eta\le\min(K\ell_*,G)$，则存在唯一 $0<\ell_\eta<\ell_*$ 使 $V_{\ell_\eta}(\eta)=V(0)$。其左侧能量升高，右侧降低。并且
$
\boxed{\left|\ell_\eta-\left(\ell_*-\eta G/K\right)\right|\le8159\,\eta^2/K.}
$
例如 $[0,1/4]$ 给出 $\ell_\eta=1/16-(255/128)\eta+O(\eta^2)$。固定区间时，严格位于两个阈值之间的通量，在零处的变化方向和走到 $\eta$ 时的净变化方向相反。此处小量条件依赖区间。

**证明。** [径向估计](Passive/OvalRadial.lean)对 $0\le c\le1$ 比较 $(s,t)$ 与 $(cs,ct)$。四根乘积中只有二次齐次项变化，单步对数差至多 $v(1-c)/3$。迭代核递推，尾项趋零，正则部分之差绝对值至多 $(1-c)/2$。取 $c=(1+x\eta)/(1+y\eta)$。对数奇异项增加 $-\log c\ge1-c$，故净增量至少 $(1-c)/2$。[双向推送](Passive/OvalScale.lean)再次处理截顶高度和对角线，得到[通量双边界](Passive/OvalFlux.lean)。结合零通量及 $\ell_*$ 处的严格符号，由介值定理得[唯一零点](Passive/OvalZero.lean)。

在零点，能量变形界及圆盘比较迫使 $|D(S-R)|\le3649\eta^3$，所以 $|f+\eta g|\le5858\eta^2$ 且 $|f|\le2301\eta$。二阶项随通量的差分可精确分解。除掉 $(b-a)(x-\ell_*)$ 后为
$
-3(a^2+ab+b^2)+ab(x+\ell_*+3ab-a^2-b^2).
$
绝对值不超过 $1+ab$。因此 $|g(x)-G|\le |f(x)|$，合并误差即得 [finite_threshold](Passive/OvalDrift.lean)。

[数值复算](verify_oval_flux.py)直接调用原余弦离散求解器，不使用三对数近似求根。四个区间、五个强度、两种网格共求根 40 次。在 $\eta=2^{-13}$ 时，估计的 $(\ell_*-\ell_\eta)/\eta$ 与预测系数的最大差约 $7.13\times10^{-5}$。这批强度用于数值检查，未要求满足保守的充分界。

## 翻号点消失的边界

固定区间定理的充分条件含 $K$，当区间变窄时可能失效。下面把这个技术问题和翻号点实际消失分开。

**统一结论。** 仍取 $0\le a<b\le1/4$。记
$
T=a^2+ab+b^2,\quad P_\eta=\ell_*-\eta G/K,\quad
L(x)=V_x(\eta)-V(0).
$
对 $0<\eta\le1/64$，[uniform_sign 与 uniform_root](Passive/OvalPivot.lean) 给出

* $x<P_\eta-12200\eta^2$ 时 $L(x)>0$。
* $x>P_\eta+12200\eta^2$ 时 $L(x)<0$。
* 若有零点，则 $|\ell_\eta-P_\eta|\le12200\eta^2$。

这里 $x\in[0,1]$，三个误差界均与区间宽度无关。对 $0<\eta\le1/8192$，[boundary](Passive/OvalBoundary.lean) 进一步给出

| 端点条件 | 允许通量中的零点 |
|---|---|
| $T<2\eta-9605\eta^2$ | 不存在。所有通量都使能量下降 |
| $T>2\eta+9700\eta^2$ | 存在唯一零点。零通量能量上升，单位通量能量下降 |
| 中间闭带 | $T$ 的上述估计未判定。精确判据为 $L(0)\ge0$，等号时零点为零通量 |

所以当端点随副路强度改变，$T/\eta$ 趋于严格小于或大于 2 的数时，两种行为最终各自确定。这是对每个参数组的结论，不含阵列长度与副路强度的联合极限。特别地，[shrinking](Passive/OvalTransition.lean) 对 $a=0,\ b^2\le\eta\le1/8192$ 直接证明
$
L(x)\le3649\eta^3-\eta^2/2<0,\qquad 0\le x\le1.
$
因而不存在对**全部**合法区间通用的正邻域，使零通量一律提升能量。即使每个固定区间都有正的临界通量，这个结论仍然成立。

**证明要点。** 写 $w=b-a$，[精确约去](Passive/OvalRelative.lean)端点差中的 $w$，定义 $H=D(S-R)/w$。利用三次与五次多项式的差商，在闭参数域逐项计算
$
H=\eta\alpha+\eta^2\beta+\eta^3d,\qquad
\alpha=(1+ab)(x-\ell_*),\qquad
w\beta=g(x),\qquad |\alpha|+|\beta|+|d|\le2307.
$
[相对半径比较](Passive/OvalDilate.lean)保留 $S-R\le S(v(R)-v(S))$ 中的 $S$。由 $R,S\le2w$，得到[两侧估计](Passive/OvalSpan.lean)。当 $H\ge0$，$L(x)\le3649\eta^3-H/2$。当 $H\le0$，$L(x)\ge-3649\eta^3-H/2$。所以只要 $|\alpha+\eta\beta|>9605\eta^2$ 就能判定反向符号。

上一节差分因子 $u$ 实际满足 $|u|\le1$。取 $M=1+ab+\eta u\ge63/64$，则
$
|(\alpha+\eta\beta)-M(x-P_\eta)|\le2307\eta^2.
$
因为 $(63/64)12200>9605+2307$，得到统一符号界。再记 $Z=(\alpha+\eta\beta)|_{x=0}$，按幂次收集有
$
2\eta-T\le Z\le2\eta-T+(ab)^2+7\eta T.
$
上界在 $T\le6\eta$ 时的修正至多 $78\eta^2$，否则用 $(ab)^2\le T/16$。单位通量处 $\alpha\ge3/4$，故在给定的小量区间始终下降。[连续性和严格单调性](Passive/OvalFlux.lean)完成零点判别。

[独立数值检查](verify_oval_flux.py)另覆盖 24 组缩区间比较。在 $a/b=0,0.25,0.75,0.99$ 上对零通量沿端点尺度各做四次求根。在 $\eta=2^{-16}$ 时，四组 $T/\eta$ 与 2 的差均小于 $3\times10^{-5}$。这是双精度计算，能量差接近舍入误差时不用于确定更高阶系数。没有推断沿尺度方向的根唯一。

**文献与范围。** [Condenser capacity and hyperbolic diameter](https://arxiv.org/abs/2011.06293) 是圆盘容量与双曲几何关系的相关工作。本节用区间缩放与差商比较截断能量。未确认已有文献中是否存在这里的通量边界，不主张首创。定理不包含标定通量的实验估计或传感器风险实测。
