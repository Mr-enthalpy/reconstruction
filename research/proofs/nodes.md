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
