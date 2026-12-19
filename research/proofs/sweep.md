# 从两次扫掠直接控制圆弧反解

[定理 16 的式 (33)](../normal-energy/readout.md) 已在 [Theorem16](Passive/Theorem16.lean) 对全部 $1\le k\le d\le Lk$ 证毕，包括两端情形。本文说明从连续构造到有限宽度的证明。取 $0\le a<b\le1/4$，下文的 $u$ 是圆弧端点的**实部**。记 $d\gamma=d\theta/\pi$，$0\le\theta\le\pi$，$t=(a+b+(b-a)\cos\theta)/2$。$\rho$ 是按区间质量归一的总质量。它在这个条件数学模型中与阵列比例耦合，不能据此把 $u$ 解释成手机的角度或衍射级次。

## 先构造转移

[式 (12)–(15)](../normal-energy/circle.md) 的两次扫掠可以都用连续密度实现。

* [复分支](Passive/SweepMap.lean)取 $c=(a+b)/2,h=(b-a)/2,v=h/(z-c)$，$r=v/(1+\sqrt{1-v^2})$，内根实部为正。对 $|z|=1$ 有 $|r|\le1/6$，外根为 $h(1-r^2)/(2r)$。由[余弦矩](Passive/SweepMoment.lean)，回扫密度 $\beta_z$ 的第 $j$ 个余弦矩是 $\Re(r^j)$，包括总质量。由[一致几何级数界](Passive/SweepDensity.lean)，$|\beta_z-1|\le2/5$。
* 写 $D_t(x)=1-2tx+t^2$，$R_u(t)=(1+t)/\sqrt{D_t(u)}$。在 $x=\cos y$ 上放置两份密度
  $$
  F_u(t,x)=R_u(t)\frac{2t}{D_t(x)}\sqrt{(1-x)(u-x)_+},
  \qquad L_u(t,x)=R_u(t)-F_u(t,x).
  $$
  [圆弧换元](Passive/SweepTransport.lean)使用 $y=2\arccos(\sqrt{(1+u)/2}\cos(\theta/2))$。[连续测试函数恒等式](Passive/SweepCircle.lean)将 $F_u$ 变为 $[-1,u]$ 反正弦概率上的 $R_u$ 减去实 Poisson 核，参数 $(R_u-1)/(R_u+1)$。于是 $F_u\ge0,L_u>0$，质量分别为 $R_u-1,1$。包括 $t=0,u=\pm1$，无需除以 $t$。
* [转移核](Passive/SweepTransition.lean) $K_u(t,s)=\int L_u(t,\cos y)\beta_{\exp(iy)}(s)\,d\gamma(y)$ 按行归一，$|K_u-1|\le2/5$。在全体联合连续函数上用 $1+\int (K_u-1)p_u\,d\gamma$ 迭代，每步质量自动归一。在概率密度上它等于原转移。[不动点](Passive/SweepStationary.lean)给出唯一联合连续归一解族 $p_u$，$1/3\le p_u\le5/3$。抽象收缩引理使用稍宽的 $2/3$，以下定量比较使用实际的 $2/5$。

## 用增量代替能量唯一性论证

令 $\rho(u)=\int R_u p_u\,d\gamma$。原文从平衡测度唯一性推出严格单调。下面的直接证明同时给出反解的条件数，完全不需要先知道这组密度满足对数势接触方程。

固定 $u\le v$，令 $\Delta R=R_v-R_u$，$D=\int\Delta R\,p_u\,d\gamma$，$M=\int|p_v-p_u|\,d\gamma$。[有理化根式](Passive/SweepSlope.lean)给出
$$
(v-u)t/2\le\Delta R(t)\le3(v-u)t .
$$
关键是 $F_v\ge F_u$，而 $L_v-L_u$ 可变号。其绝对值不超过 $2\Delta R-(L_v-L_u)$，后者对角度积分为 $2\Delta R$。由于 $\int(L_v-L_u)=0$，回扫时可减掉常数 1。因此[逐点核差](Passive/SweepVariation.lean)至多为 $4\Delta R/5$。

将两份不动点方程相减，先变核再变密度。后一项利用 $\int(p_v-p_u)=0$ 再减掉常数 1。得到
$$
|p_v(s)-p_u(s)|\le 4D/5+2M/5,\qquad M\le4D/3.
$$
又 $1\le R_v\le5/3$，从 $R_v$ 减去 $4/3$ 后得到[反馈界](Passive/SweepFeedback.lean)
$$
|\rho(v)-\rho(u)-D|\le M/3\le4D/9 .
$$
由 $\int t\,d\gamma=(a+b)/2$ 和上述密度界，[最终结论](Passive/SweepInverse.lean)为
$$
\boxed{\frac5{108}(a+b)(v-u)\le\rho(v)-\rho(u)
\le\frac{65}{18}(a+b)(v-u)} .
$$
因而在整段上，反解的 Lipschitz 常数至多为 $108/[5(a+b)]$，其对 $a+b$ 的阶也由另一侧锁定。无论区间多窄，只要远离零，估计都不因区间宽度趋零而爆炸。这里比较的是同一固定区间内两次反解，对端点 $a,b$ 的标定误差另需分析。

[端点与质量](Passive/SweepMass.lean)满足 $\rho(-1)=1$ 及 $1+(a+b)/3\le\rho(1)\le5/3$。于是任意目标 $r\ge1$ 唯一决定 $u$ 使 $\rho(u)=\min(r,\rho(1))$。超过闭合质量时，差额可以分配给均匀圆周。这个结论尚未把闭合质量认定为指数平台的精确起点。

## 写回测度方程

取 $k,m>0$，目标 $r=(k+m)/k$。[SweepBalance](Passive/SweepBalance.lean) 构造
$
q(y)=\int L_u(t,\cos y)p_u\,d\gamma,\qquad
g(y)=\frac{k+m-kq(y)}m .
$
由 $0\le q\le\rho(u)\le r$ 和 $\int q=1$，两者都是连续概率密度。若 $u<1$ 且 $\cos y\ge u$，则 $F_u=0$，所以 $q=\rho(u)=r$，$g=0$。若 $u=1$，则 $g$ 自动包含超过闭合值的均匀质量。反过来，只用 $y=0$ 的质量守恒和支撑条件就能推出 $\rho(u)=\min(r,\rho(1))$。因此 [Match.determined](Passive/SweepMatch.lean) 给出此构造中参数和剩余密度的唯一性。没有声称任意解测度都由此表示。

[区间测度](Passive/SweepAxis.lean) $\mu$ 是 $p_u\,d\gamma$ 在 $t$ 下的像，$\xi$ 是 $q\,d\gamma$ 在 $e^{iy}$ 下的像。这里 $\xi$ 只用作辅助扫掠测度，取上半圆即可。由 Fubini 得 $p_u(s)=\int q(y)\beta_{\exp(iy)}(s)\,d\gamma(y)$，再对任意可测集合积分，得到原来的区间回扫等式。

[圆周测度](Passive/SweepChart.lean) $\nu$ 是 $g\,d\gamma$ 在 $\pm\sin y/(1-\cos y)$ 两份像的平均。分母为零的端点为零测集。两份像在 chart 上的实部都是 $-\cos y$，与 axis 的反射一致。由 $\theta\mapsto\pi-\theta$ 的保测性和逐点守恒式，对一切可测 $S$ 得
$
m\nu\{\Re\operatorname{chart}\in S\}+k\xi\{-\Re z\in S\}
=(k+m)\omega_{[-1,1]}(S).
$

[laws_exist](Passive/SweepMatch.lean) 因此证明 [Swept](Passive/NodeSweep.lean) 对每个正整数对都可解。[estimate](Passive/SweepSupport.lean) 进一步用 $-\Re z\le u$ 的几何接触条件代替对 $\nu$ 几乎处处的下界。$m=0$ 的宽度已由[独立端点证明](Passive/NodeEdge.lean)给出。

## 区间接触，包括端点

这里沿用程序中的正号势 $\int\log|z-t|$，与[原文第 1 节](../normal-energy/circle.md)的负号势互为相反数。对 $|r|<1$ 写
$
H(w,x)=1-2w\cos x+w^2,\qquad
P(r,x)=\Re\frac{1-r^2}{H(r,x)}.
$
由[复对数级数](Passive/SweepLogSeries.lean)和上述余弦矩，[SweepLog](Passive/SweepLog.lean) 证明 $|w|<1$ 时
$
\int P(r,x)\log|H(w,x)|\,d\gamma(x)=
\log|1-wr|+\log|1-w\bar r|.
$
求和与积分交换使用 $\sum_{j\ge1}2|w|^j\int|P|\,d\gamma$ 控制。此控制在 $|w|=1$ 失效。

另取 $w=e^{iy}$。对 $0\le s\le1$、$|\zeta|=1$，由 $1-s\le|1-s\zeta|$ 和三角不等式得 $|1-\zeta|\le2|1-s\zeta|$。把两个因子合并得到[逐点控制](Passive/SweepMajorant.lean)
$
|H(w,x)|/4\le |H(sw,x)|\le4 .
$
而 $|H(w,x)|=2|\cos y-\cos x|$。[小球与层积分](Passive/SweepSingular.lean)给出它几乎处处非零，且对数绝对可积。因此使用 $\log 4+|\log|H(w,x)||$ 作为控制函数，[径向极限](Passive/SweepBoundary.lean)成立，右侧变为 $\log|H(r,y)|$。对任意 $l<d$ 和 $T(x)=(l+d+(d-l)\cos x)/2$，得到包含端点的[区间恒等式](Passive/SweepInterval.lean)
$
\int P(r,x)\log|T(y)-T(x)|\,d\gamma(x)
=\log((d-l)/4)+\log|H(r,y)|.
$
取区间 $[a,b]$，代入该区间的复参数 $r=r(z)$，右侧等于 $\log|z-T(y)|+\log|r(z)|$。这一步[直接核对复分支](Passive/SweepPoint.lean)，没有将实点源公式外推到复点源。

令 $t\in[a,b]$，$C_t(y)=\log|e^{iy}-t|$。由[回扫与 Fubini](Passive/SweepLine.lean)，反射后区间势为
$
U_\mu(-t)=\int q C_t\,d\gamma+\int q(y)\log|r(e^{iy})|\,d\gamma(y).
$
[投影恒等式](Passive/SweepReal.lean)给出 $U_\nu(-t)=\int g C_t\,d\gamma$ 及 $\int C_t\,d\gamma=0$。于是 $kq+mg=k+m$ 恰好消去全部 $C_t$ 项。[Match.line](Passive/SweepContact.lean) 证明
$
kU_\mu(-t)+mU_\nu(-t)=k\int q(y)\log|r(e^{iy})|\,d\gamma(y).
$
这是对每个区间点的等式。常数没有通过拟合选取。

## 支撑弧以外的正项展开

令 $-1<u\le1$，$-1\le x\le1$，$t\in[a,b]$，$R=R_u(t)$，$r=(R-1)/(R+1)$，$H=(u+1)/4$，$X(y)=T_{[-1,u]}(y)$。先在换元后的坐标中考虑**两倍**单点势中依赖 $x$ 的部分
$
W_t(x)=\log D_t(x)+\int(R-P(r,y))\log|x-X(y)|\,d\gamma(y).
$
常数 $\log 2$ 所乘的质量不随 $x$ 变化，故暂略去。由[弧内公式](Passive/SweepInner.lean)，在 $x\le u$ 上它等于
$
B_t=\log D_t(u)+(R-1)\log H-2\log(1-r).
$
在 $x>u$ 上，[有理化](Passive/SweepOuter.lean)取
$
h=\sqrt{(x-u)/(x+1)},\qquad s=(1-h)/(1+h).
$
有 $x-X(y)=(H/s)D_s(\cos y)$，且 $D_t(x)(1-h^2)=D_t(u)(1-R^2h^2)$，所以 $Rh<1$。[弧外积分](Passive/SweepExterior.lean)中两个对数矩直接由圆盘内部公式给出。利用 $1-rs=(1-r)(1+Rh)/(1+h)$ 合并所有对数，[差值](Passive/SweepJump.lean)成为
$
B_t-W_t(x)=J(Rh)-R J(h),\qquad J(h)=\log(1+h)-\log(1-h).
$
[奇次级数](Passive/SweepGap.lean)的一次项为零，余项各自非负，故
$
B_t-W_t(x)=\sum_{j\ge1}\frac{2(R^{2j+1}-R)}{2j+1}h^{2j+1}
\ \ge\ \tfrac23(R^3-R)h^3 .
$
[arc_field](Passive/SweepArcPotential.lean) 由此得到全域上界及弧内等式。$t=0$ 时 $R=1$，弧外差值也为零。证明没有假定每个点都有严格间隙，亦不需要在支撑端点对对数势求导。

## 从实部坐标回到完整圆周

[截断极限](Passive/SweepClip.lean)取 $\log\max(|x-t|,\epsilon)$，其中 $0<\epsilon<1$。在 $x\ne t$ 处其绝对值不超过 $|\log|x-t||$。[free_log](Passive/SweepFreeLog.lean) 由两侧可积控制把连续测试函数恒等式推广到奇异对数。对 $m>0$，[arc_open](Passive/SweepTotal.lean) 已证 $u>-1$，因此这里不会碰到长度为零的区间。

给定 $|z|=1$，令 $x=-\Re z$。若 $w$ 是 chart 上半圆坐标，则 $\Re w=-\cos y$。[配对公式](Passive/SweepPair.lean) 为
$
|z-w||z-\bar w|=2|\Re z-\Re w|=2|x-\cos y|.
$
记 $J_x(y)=\log(2|x-\cos y|)$。由反正弦概率的积分公式 $\int J_x\,d\gamma=0$，奇点为零测集。由[对称测度积分](Passive/SweepPairLaw.lean)，
$
2mU_\nu(z)=m\int gJ_x\,d\gamma=-k\int qJ_x\,d\gamma .
$
[交换积分次序](Passive/SweepKept.lean)前检查了有界连续因子与奇异对数乘积的绝对可积性。代入 $L_u=R-F_u$，得到[总势](Passive/SweepTotal.lean)
$
2(kU_\mu(z)+mU_\nu(z))=k\int p_u(t)
\big[W_t(x)+(R_u(t)-1)\log 2\big]\,d\gamma.
$
这里 $t$ 按区间的反正弦参数取值。逐点与 $x=-1$ 比较，[Match.contact](Passive/SweepClosed.lean) 即得全圆上界和 $x\le u$ 上的等式。这也解释了为什么投影坐标的符号和共轭配对的 $1/2$ 都必须保留。

## 有限读数定理

[最终定理](Passive/Theorem16.lean) 中的 $E$ 只含 $a,b$ 及 $0\le a<b\le1/4$ 的证明。给定 $L\ge1$，存在同一正整数 $p$，对所有 $1\le k\le d\le Lk$ 有
$
(k+1)^{-p}R\le w_k\le e_k\le(k+1)^pR,\qquad
R=\exp(-k\,\mathrm{Long.Q}(a,b,k/d)).
$
注意程序中 $Q$ 的自变量是原文 $d/k$ 的倒数。$w_k$ 是 [best](Passive/NodeBounds.lean) 对所有线性合成空间取的下确界，$e_k$ 是本构造的 [fixed](Passive/NodeBounds.lean)。当 $d>k$，取上面已证明存在的圆弧解和区间中分位点，节点与构造时的选择无关。当 $d=k$，直接取 Chebyshev 零点，使用[精确端点宽度](Passive/NodeEdgeRate.lean)。正质量情形的幂次增加 2 足以同时覆盖端点。最终定理没有扫掠方程、接触条件、分布或能量极限作为外加假设。证明使用[固定比例放大](Passive/NodeIdentity.lean)识别指数，故未复现原文独立于 Gram 极限的全部证明路径。

这里的 readout 使用经典选择和实数广义逆。结论控制未归一法向曲线宽度。有限精度的节点计算、读数存储和噪声扰动仍需各自的误差估计。

## 核查范围

[分弧数值积分](verify_sweep.py)分别对原角度和变换后角度求积，检查四个测试函数、两个退化端点、窄区间、靠零区间及 28 对质量变化。检查还覆盖反射坐标、回扫和闭合后增加均匀质量。浮点复算中，$y\simeq1.56\times10^{-7}$ 时直接用 $1-\cos y$ 得到约 $1.36\times10^{-10}$ 的圆周坐标误差，脚本改用 $\cot(y/2)$。它没有参与 Lean 的证明。[Buyarov 与 Rakhmanov](https://doi.org/10.4213/sm407)研究了实轴外场平衡测度随质量的变化。这里给出耦合核的具体估计，未确定是否存在等价的已发表常数界，不主张首创。

[对数奇点复算](verify_sweep_contact.py)另在奇点两侧分段积分，覆盖 75 组实、复点源和端点，最大差约 $2.13\times10^{-14}$。另在变换后区间上直接检查 54 组弧内外势，最大差约 $1.72\times10^{-12}$。

另对 21 组反射圆周总势直接积分，与由单点差值积分得到的结果比较。各段用 72、144、288 个 Gauss 节点时，最大差依次为 $5.96\times10^{-8}$、$3.78\times10^{-9}$、$2.38\times10^{-10}$。测试要求连续下降并在最细网格上低于 $10^{-8}$。这些数值只检验独立实现。
