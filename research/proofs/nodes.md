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
在单位盘内，这正是两块的加权对数势。对单个距离 $0<d\le 2$，$2\int_0^\infty\mathbf 1_{d\le r(u)}du=\log(2/d)$，再按非负函数交换积分。此处的连续势释义与原文一致，机器证明直接采用圆盘质量积分定义。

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
两套网格要求使用相同的圆盘质量函数。该式包含 $m=0$，此时上界配置有一个外点，仍须选在达到 $B$ 的位置。若 $C$ 至多随 $k$ 线性增长、$n/k$ 有界且 $A-B=-kQ(d/k)$，即得式 (33) 的多项式损失。均衡条件与 $Q$ 的精确对应仍须证明。
