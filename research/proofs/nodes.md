# 从实读数到两套有限节点的势差

[定理 16](../normal-energy/readout.md) 中 $n=d+1=k+1+m$，$m=d-k$。这里覆盖[单节点交换证明](../normal-energy/exchange.md)的任意两套节点版。$E$ 是实谱比集合，$p(t)=((-t)^l)_{l<n}$。$e_k$ 表示固定实节点行空间的最坏绝对欧氏距离，$w_k$ 是所有至多 $k$ 维实空间的最优值。Lean 用下确界定义二者，不要求取到最优投影。

## 两个有限证书

取 $X=(-s_1,\ldots,-s_k,q_1,\ldots,q_{m+1})$，$Y=(-y_1,\ldots,-y_{k+1},p_1,\ldots,p_m)$。各自内部互异，$s_i,y_i\in E$，外点在单位圆上。记 $\ell_i$ 为对应配置上的 Lagrange 基本多项式。若
$$
|\ell^X_{k+j}(-t)|\le U\quad(t\in E),\qquad
|\ell^Y_i(z)|\le B\quad(i\le k+1,\ |z|=1),
$$
则 [NodeBounds.certificate](Passive/NodeBounds.lean) 给出
$$
\frac1{(k+1)B}\le w_k\le e_k\le (m+1)\sqrt n\,U .
$$

[Cardinal](Passive/Cardinal.lean) 对每个单项式插值并取实部，保留前 $k$ 个实节点部分。其余项分别具有不超过 $\sqrt n\,U$ 的实向量长度。[NodeDual](Passive/NodeDual.lean) 对复多项式证明有限 Parseval 等式，将系数取实部得到范数至多 $B$ 的实线性泛函。对 $k+1$ 个近似向量的任意非零线性关系，使用最大绝对系数对应的泛函，得到下界。证明只需 $y_i\in E$ 及 $|q_j|=1$，故 Lean 没有再限制 $s_i,p_j$。应用时仍按以上规定选择。

## 用完整截断和代替删点乘积

给定 $h>0$，对配置 $v$ 定义
$$
H_v(z)=\sum_j\log\max(h,|z-v_j|).
$$
若每对不同位置距离至少为 $h$，则 [NodePotential.potential_bound](Passive/NodePotential.lean) 给出
$$
|\ell_i^v(z)|\le\exp(H_v(z)-H_v(v_i)).
$$
分母中除自身外的各项均未被截断，分子各项只增不减。将自身也加回时再多乘 $\max(h,|z-v_i|)/h\ge1$。这允许测试点与任一节点重合。

若 $H_X(-t)\le A+\delta$，$H_X(q_j)\ge C-\delta$，$H_Y(-y_i)\ge A-\delta$，$H_Y(z)\le C+\delta$，则同文件的 two_sided 给出
$$
\frac{e^{A-C-2\delta}}{k+1}\le w_k\le e_k
\le(m+1)\sqrt n\,e^{A-C+2\delta}.
$$

[有理数复核](verify_nodes.py) 使用平方距离与乘积，检查 720 组，其中 240 组分子为零。取实节点 $0,-1/16$，截断高度 $h=1$，测试点 $1$，交换第一个节点时左侧为 $17$，右侧为 $17/16$。去掉间距条件后该不等式会失败。

给出 $A-C=-kQ(d/k)$ 和 $\delta=O(\log(k+1))$ 即可用于式 (33)。以上结果没有假定任意节点都满足该要求。平衡测度和分位点给出这些常数的连续论证另计。圆周节点仅用于证明，唯一实际的行空间由 $s_i$ 指定。

## 由两块中分位网格推出显式损失

令 $r(u)=2e^{-2u}$。记 $f_z(u)=k\mu_z(u)+m\nu_z(u)$，其中两项分别为单位概率在以 $z$ 为心、半径 $r(u)$ 的闭盘中的质量。若 $m=0$，第二项消失。定义
$$
P(z)=(k+m)\log 2 -2\int_0^\infty f_z(u)\,du .
$$
在单位盘内，这正是两块的加权对数势。对单个距离 $0<d\le 2$，$2\int_0^\infty\mathbf 1_{d\le r(u)}du=\log(2/d)$，再按非负函数交换积分。[NodeLayer](Passive/NodeLayer.lean) 与 [NodeMass](Passive/NodeMass.lean) 已由小球界证明正权块上距离几乎处处为正、对数可积并验证此等式。零权块单独消去。

[NodeCount](Passive/NodeCount.lean) 对有限节点严格证明
$$
H_v(z)=n\log 2-2\int_0^L N_z(u)\,du,\qquad h=r(L),
$$
其中 $N_z$ 是盘内节点数。[NodeProfile](Passive/NodeProfile.lean) 若 $0\le f_z(u)\le C e^{-u}$ 可测、$|N_z-f_z|\le D$，则完整截断和相对 $P(z)+\log 2$ 的误差至多 $2(LD+Ce^{-L})$。多出的一份 $\log 2$ 来自 $n=k+m+1$，两边相减时消去。

[NodeGrid](Passive/NodeGrid.lean) 要求每个块的盘内事件在累计质量坐标下是区间或区间的补，按中分位取点，允许端点取舍。每个前缀的计数误差至多 $1/2$，故每块误差至多 1。加一个节点后仍与原质量比较，误差至多 2。[NodeSpacing](Passive/NodeSpacing.lean) 将两块合并得 $D=3$。若 $Ce^{-L}<1/2$，同块两个节点相距至多 $h$ 会迫使以其中一个为心的圆盘至少有两个点，但其对应的网格质量严格小于 1，矛盾。这里用到有两个点的块原质量至少为 1。两块之间的距离至少为 $3/4$。

[theorem16_profile](Passive/NodeRate.lean) 取 $L=\log(4(C+1))$。若 $P(-t)=A$ 在 $E$ 上成立、$P\le B$ 在圆上成立且 $X$ 的圆周节点满足 $P\ge B$，则
$$
\frac{e^{A-B}}{(k+1)T}\le w_k\le e_k
\le(m+1)\sqrt n\,T e^{A-B},\qquad T=e^2[4(C+1)]^{12}.
$$
两套网格要求使用相同的圆盘质量函数。该式包含 $m=0$，此时上界配置有一个外点，仍须选在达到 $B$ 的位置。若 $C$ 至多随 $k$ 线性增长、$n/k$ 有界且 $A-B=-kQ(d/k)$，即得式 (33) 的多项式损失。下面从宽度极限反推这个对应。

## 从实际概率律构造两套节点

[NodeLaw.theorem16_measure](Passive/NodeLaw.lean) 对实轴上的两份概率律直接定义中分位读数。实轴参数 $x$ 对应 $-x$，圆周参数 $x$ 对应 $(1-x^2+2ix)/(1+x^2)$。该圆周坐标省去 $-1$ 一点。正权块的小球界排除了该点的原子。$m=0$ 时可以选择集中在参数零的辅助概率，使唯一外点为 $+1$，与实轴符号反转一致。

[NodeQuantiles](Passive/NodeQuantiles.lean) 用分布函数广义逆构造 $x_i$，满足
$$
\mu((-\infty,x_i))\le (i+1/2)/j\le\mu((-\infty,x_i]),\qquad
\mu((y,x_i])>0\ \ (y<x_i).
$$
因此即使分位值正好落在分布函数的平台上，也能选中支撑点。这里 $j$ 为本块节点数，$i$ 从零开始。$j=0$ 时指标集为空。[NodeCDF](Passive/NodeCDF.lean) 把有序区间拆成两个下闭集之差，并处理补集。[NodeDisks](Passive/NodeDisks.lean) 对每个圆盘证明两个参数原像均由二次不等式描述，所以计数前提自动成立。

定理的输入是 $0\le a<b\le1/4$，实轴概率集中在 $[a,b]$，总质量为 $k+m$ 的组合测度在单位盘内任一圆心、半径 $0<r\le2$ 的闭盘中质量至多 $C_0\sqrt r$，以及以上三条势条件。此处第三条要求圆周参数分布的上述左侧支撑点都满足接触条件。输出是前节双边界，取 $C=\sqrt2\,C_0$。尚未证明原文指定平衡测度满足所有输入。

## 由固定比例放大识别势差

[NodeIdentity.identify](Passive/NodeIdentity.lean) 给出了一个逆向论证。取任意满足上节条件的两份概率律，$k>0$。同时将 $k,m$ 放大 $j$ 倍，$j=1,2,\ldots$。保持概率律不动，重新取分位节点，阵列宽度为 $j(k+m)+1$。小球常数变为 $j C_0$，势与接触值都乘以 $j$。因此有限界夹出的最优绝对宽度开 $jk$ 次方后趋于 $\exp((A-B)/k)$。[NodeFactors](Passive/NodeFactors.lean) 验证全部多项式因子开根后趋于一。

另一方面，[NodeScale](Passive/NodeScale.lean) 证明绝对与相对宽度相差至多两倍，并应用定理 12 的比例极限。因此
$$
A-B=-k\,\mathrm{Long.Q}(a,b,k/(k+m)).
$$
Lean 的比例是原文 $d/k$ 的倒数，$d=k+m$。该论证对每一对固定的整数分别成立，包括 $m=0$。它既不需要假设概率律唯一，也无需另算两个势常数。[theorem16](Passive/NodeIdentity.lean) 将等式代回原有限窗。要得到原文的统一结论，仍须对指定平衡律证明这些条件及 $C_0=O(k)$ 的一致性。

## 没有圆周质量时的精确解

对 $0\le a<b$，$k\ge1$，$d=k$，直接取
$$
t_i=(a+b)/2-(b-a)\cos((i+1/2)\pi/k)/2,\quad 0\le i<k.
$$
这些是反正弦律的中分位点（分布解释见纸面公式，Lean 直接使用余弦）。令 $c$ 是 $P(z)=T_k((2z+a+b)/(b-a))$ 的升幂系数。[edge_exact](Passive/NodeEdge.lean) 无需 Balance，给出未归一的精确等式
$$
e_k=w_k=1/\|c\|_2 .
$$
[theorem16_edge](Passive/NodeEdgeRate.lean) 将式 (33) 加强为
$e^{-kQ(1)}\le w_k=e_k\le 2\sqrt{k+1}\,e^{-kQ(1)}$。
[式 (8)](Passive/NodeUnit.lean) 对 $b\le1/4$ 证明单位法向宽度在 $\sqrt{1-b^2}/\|c\|_2$ 与 $1/\|c\|_2$ 之间。

证明的有限维核心如下。

1. 令 $v_i$ 为从大到小排列的 $k+1$ 个非正极值点。每个 Lagrange 基 $L_i$ 分母恰有 $i$ 个负因子，分子系数均非负。[逐项符号证明](Passive/NodeSigns.lean) 给出 $\sum_i|[z^j]L_i|=c_j$。故任意系数向量 $u$ 在这些点上取值的模若至多 $M$，就有 $|u_j|\le Mc_j$。
2. [任意空间下界](Passive/NodeSharp.lean) 取合成矩阵的非零左零向量 $u$。若各极值点残差至多 $r$，Cauchy–Schwarz 给出 $M=r\|u\|_2$，故 $1\le r\|c\|_2$。
3. [投影与可达性](Passive/NodeOptimal.lean) 用根处的基证明合成映射单射。值域包含于 $c^\perp$，维数相等，故正交投影可以由这些读数实现，残差恰为 $|P(-t)|/\|c\|_2$。最后由非负系数和 $P(1)=\cosh(kQ(1))$ 得到指数界。

[有理数复算](verify_alternation.py) 检查 1596 组节点与符号顶点。若节点跨过零，取 $\pm1/4$，交替插值的常数项为零，常值插值的常数项为一。此例反驳逐系数控制，未否定欧氏范数最优性。

## 从两条测度等式到统一次数

[NodeSweep](Passive/NodeSweep.lean) 使用[原文](../normal-energy/circle.md)式 (12)、(15) 的两个等式。设 $\xi$ 是未反射的圆周概率。实轴概率 $\mu$ 等于 $\xi$ 按式 (12) 扫到 $[a,b]$ 的结果。圆周参数概率 $\nu$ 按 chart 映射后已反射，因此对每个实 Borel 集 $S$ 要求
$$
m\nu\{\Re(\mathrm{chart})\in S\}+k\xi\{-\Re z\in S\}
=(k+m)\omega_{[-1,1]}(S).
$$
只要求实部投影的等式。$m=0$ 时无须除零。根函数仅需几乎处处满足平方等式并给出上述扫掠概率，未声称任一分支都给出概率。

[NodeArcsine](Passive/NodeArcsine.lean) 证明对 $\theta,\phi\in[0,\pi]$，
$$
|t(\theta)-t(\phi)|\ge(b-a)((\theta-\phi)/\pi)^2,\qquad
t(\theta)=(a+b)/2+(b-a)\cos\theta/2.
$$
用和差化积和半区间的正弦下界即可。短区间在角度空间的原像在任意一个原像点的两侧最多各伸展 $\pi\sqrt{2r/(b-a)}$。式 (12) 的密度绝对值至多 $(5/4)/(3/4)=5/3$。圆盘投影在半径 $r$ 的短区间内。[NodeDensity](Passive/NodeDensity.lean) 因此给出
$$
C_0=\tfrac{10}3 k\sqrt{2/(b-a)}+2(k+m).
$$

[NodeUniform](Passive/NodeUniform.lean) 与 [equation33](Passive/NodeEquation33.lean) 证明给定 $a,b,L$，存在同一个自然数 $p$，使上述两式与三条势条件的**所有**解在 $k\ge1,\ k+m\le Lk$ 下满足
$$
R/(k+1)^p\le w_k\le e_k\le(k+1)^p R,\qquad R=e^{-k\,\mathrm{Long.Q}(a,b,k/(k+m))}.
$$
证明未将测度方程解的存在当作结论。[两次扫掠](sweep.md)已构造连续不动点并按质量唯一选取参数。[测度构造](Passive/SweepMatch.lean)已给出所有正整数 $k,m$ 的扫掠方程解。[具体测度版](Passive/SweepSupport.lean)已由[区间接触](Passive/SweepContact.lean)消去区间条件，[圆周总势](Passive/SweepClosed.lean)也已证上界及支撑弧接触。[统一式 (33)](Passive/Theorem16.lean) 已将两端分支合并，不再要求给定测度。

## 接触等式可以只在几乎处处成立

[NodeShift](Passive/NodeShift.lean) 和 [NodeContinuity](Passive/NodeContinuity.lean) 对同一小球界推出显式连续性估计。若 $0\le h\le L$，两个圆心在闭单位盘内且距离至多 $2e^{-2L}(e^{2h}-1)$，则
$$
|P(z)-P(w)|\le 2\sqrt2 C_0(h+e^{-L}).
$$
在 $h<u\le L$ 只需把以 $z$ 为心的圆盘包含到以 $w$ 为心、参数 $u-h$ 的圆盘中。积分起始段用长度 $h$ 估计，尾段用小球界。交换两个圆心得另一侧。取 $L\ge1$、$h=e^{-L}$ 即得一致连续性，包含对数奇点所在的支撑。

[equation33_ae](Passive/NodeContact.lean) 保留扫掠条件，将三条势条件分别弱化到区间 Lebesgue 几乎处处、圆周角 Lebesgue 几乎处处以及相对于 $\nu$ 几乎处处。最后一项用广义逆的左侧支撑性质恢复，覆盖恰落在分布平台上的分位点。这里没有假定对数势可微。
