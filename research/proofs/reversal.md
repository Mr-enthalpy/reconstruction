# 同一被动副路在两类窗口上的风险反转

沿用[式 (23)](../normal-energy/satellite.md) 与[风险定义](plateau.md#式-23-的非负场景风险)。比较同一谱比区间 $[a,b]\subset[0,1/4]$、同一读数预算 $k$ 和同一传感器噪声半径下，有无固定副路两种相机。每次只有一次场景曝光。假设两路径强度可加，$\eta,\ell$ 已知。副路对同一探测模式的相干干涉没有由这个证明自动处理。以下取 $k\to\infty$，$1\le k<n$，$n=d+2$ 为像素数，物点数 $n-1$。

## 短阵列极限

设 $c=1+\ell\eta$，$0\le\ell\le1$，$0\le\eta\le1/64$。当 $k/n\to1$ 时，式 (25) 的无噪指数为
$$
S_\eta=\operatorname{arccosh}
\frac{2(1+\eta)+c(a+b)}{c(b-a)} .
$$
若 $\epsilon>0$ 且 $-\log\epsilon/k\to\gamma\ge0$，指数变为 $\min(S_\eta,\gamma)$。[证明](Passive/OvalShort.lean)覆盖 $n-k=1$ 和任意 $n-k=o(k)$。$k=n$ 没有纳入。比较两个 arccosh 的自变量，其差精确等于 $2\eta(1-\ell)/(c(b-a))$。对正 $\eta$，$\ell<1$ 时指数严格上升，$\ell=1$ 时不变。

### 为什么出现 $1+\eta$

对式 (24) 的无符号递推多项式 $p_i$ 令 $p_{-1}=0$。对 $s=(1+\eta)z$，
$$
z p_i(s)=\frac{p_{i+1}(s)+\eta p_{i-1}(s)}{1+\eta}.
$$
在级次上每次向右走的权重为 $1/(1+\eta)$，向左走为 $\eta/(1+\eta)$，走到 $-1$ 的权重消失。因此每个 $z^j$ 都能在原递推基中以二范数不超过 1 的系数表示，只要 $j<n$。[换基证明](Passive/OvalMonomial.lean)只使用一个方向的范数界。反向只需对 $0\le s\le1+\eta$ 验证
$$
|p_j(s)|+\tfrac12 |p_j(s)-p_{j-1}(s)|\le\tfrac32 .
$$
将 $p_{j+1}$ 写成 $(s-\eta)p_j+\eta(p_j-p_{j-1})$，用 $|s-\eta|+(1+\eta-s)/2\le1$ 即可归纳。[外推与子空间交点](Passive/OvalOutside.lean)保留原传感器系数的欧氏范数，不需要换基在两个方向上一致有界。

置 $A=ca/(1+\eta),B=cb/(1+\eta)$。令 $H_{A,B}(z)=\operatorname{arccosh}((2z+A+B)/(B-A))$。取真实消元方向在有效谱比区间上的反正弦 Gram 矩阵，降序第 $k+1$ 个特征值记为 $\lambda$。它与归一化迹基的广义谱使用不同范数。对任意 $0\le h<1$，
$$
\frac{e^{-n H_{A,B}(1)}}{4n^3}
\le \frac{\sqrt\lambda}{2}
\le 4 n^3 \exp\big((n-k)H_{h,1}(1)-kH_{A,B}(h)\big).
$$
[下界](Passive/OvalEdgeLow.lean)对单位特征向量的多项式使用区间一致界 $n\sqrt\lambda$，再对每个单项式使用上述系数表示。[上界](Passive/OvalEdgeHigh.lean)在前 $k+1$ 个主方向中找出一个多项式，使其含有缩放 Chebyshev 因子。剩下的次数小于 $n-k$，可以用 $[h,1]$ 上的界外推回 $[-B,-A]$。取极限的步骤复用[实轴夹逼](exterior.md)。[谱与法向宽度的连接](Passive/OvalEdgeLimit.lean)和[非负场景风险界](Passive/OvalRisk.lean)给出式 (25)。

## 何时能观察到反向排序

记 $V_\eta$ 为[平台指数](plateau.md)，指极限读出比例在 $[0,1/2]$ 的无噪指数。令 $f=(b-a)(1+ab)(\ell-\ell_*)$，$g$ 为[二阶端点系数](Passive/OvalEndpoint.lean) secondChange。下列两个充分条件任选其一，均取 $0<\eta\le1/64$ 和 $\ell<1$。

* $\ell>\ell_*$ 且 $12000\eta\le f$。
* $\ell=\ell_*$ 且 $12000\eta\le g$。

在这两个区域 $S_\eta>S_0$ 且 $V_\eta<V_0$。[反转定理](Passive/OvalReversal.lean)以同一 $k$ 序列比较短阵列和平台阵列。无噪时充分大的每一项在短阵列满足 $R_\eta<R_0$，在平台阵列满足 $R_\eta>R_0$。有限强度区域之外未由该充分条件判定。判据允许固定的正副路，未给出“充分大”所需的具体 $k$。

带噪时，两端的**极限指数**同时严格反转当且仅当
$$
\boxed{\gamma>S_0=\operatorname{arccosh}\frac{2+a+b}{b-a}.}
$$
原因是短阵列要求 $\gamma>S_0$，平台要求 $\gamma>V_\eta$。把长窗截回短窗比较两个宽度，得 $V_0\le S_0$，又有 $V_\eta<V_0$，第二条要求自动满足。该严格条件足以推出两端有限风险最终反向排序。阈值以下或恰好接触时，指数相同并不能确定有限误差的排序。

## 读出比例的交点

[连续性与交点](Passive/OvalCrossing.lean)从任意趋近比例的实际风险极限构造连续函数 $Q_\eta(\alpha)$。对 $\alpha\in[1/2,1]$，用对角序列使有限窗的比例和风险指数同时逼近指定值。在上述反转区域，两端异号保证
$$
\exists\,\alpha_*\in(1/2,1),\qquad Q_\eta(\alpha_*)=Q_0(\alpha_*).
$$
这是两个相机的读出比例交点。它和固定比例下改变通量的临界点是两种不同的量。未证明交点唯一，也未断言有限窗口恰好相等。

## 同时控制所有窗口与噪声水平

固定相机参数，令 $B=b-a,\ D=64/B,\ C=2D^2$。记 $R(\epsilon)$ 为给定窗口和读数的风险，$M=\max(R(0),\min(1,\epsilon))$。[有限比较](Passive/OvalEnvelope.lean)给出 $M/C\le R(\epsilon)\le CM$。这使用同一相机在两个噪声水平下的最优风险，允许分别选择读出。

取 $T_{k,\epsilon}(x)=x$ 当 $\epsilon=0$，其余取
$T_{k,\epsilon}(x)=\min(x,-\log(\min(1,\epsilon))/k)$。有限窗下把无噪指数代入 $T$，与真实带噪指数之差至多 $\log C/k$。
由[无噪一致收敛](Passive/OvalUniform.lean)和 $T$ 的非扩张性，得到[全窗口公式](Passive/OvalAllWindows.lean)
$
\forall\delta>0\ \exists K\ \forall k\ge K,\ n>k,\ \epsilon\ge0,\qquad
\left|-\frac{\log R(\epsilon)}k-T_{k,\epsilon}(Q_\eta(k/n))\right|<\delta.
$
这是固定物理参数下同时关于窗口和噪声的一致结论。两者均可随 $k$ 振荡。若无噪界不一致，就能选取任意大 $k$ 的反例，再抽取比例收敛的子列，与连续性和该比例的风险极限矛盾。此论证没有给出无噪一致收敛的速度。

## 复算

[独立程序](verify_oval_edge.py)用有理数检验 345 组步进、丢弃边界和递推不等式。另以 120 位十进制精度构造 $n=4,9,16,24$ 的真实递推 Gram 矩阵，使用余弦中点求积检查 128 组双边谱界，覆盖无副路、两端通量关系和临界通量。没有把这些有限矩阵的特征值当作直接测得的重建风险。
