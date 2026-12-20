# 直接比较有限矩阵束两侧的相消量

[定理 19](../normal-energy/domain.md) 的原下界经由半轴检验、尾差和解析插值。在仅需读数下界时，可以直接对有限法向的有理组合做估计。下面的有限命题已由 [Transfer.euclidean](Passive/RayEuclidean.lean) 证明，允许一般矩形矩阵束。

## 有限命题

取 $n=k+1>0$，复线性映射 $F,G:X\to Y$ 和 $e\in Y$。给定有界开集 $U$ 内的点 $a_i$ 及双线性左法向
$$
v_i(e)=1,\qquad v_i F=a_i v_iG.
$$
设 $C,E\ge0$ 且 $2ne^{1}CE\le1/2$。对每个 $z\in\partial U$ 要求两项[可检验条件](Passive/RayRelative.lean)。

* 对所有 $y$ 能写成 $y=b e+(F-zG)x$，$|b|,\|Gx\|\le C\|y\|$。
* 存在非零步长 $h\in\mathbb C$，$n^3|h|<\min_i|z-a_i|$。在 $w_j=z+j^2h$，$1\le j\le n$，均有 $w_j\notin U$，且各自存在 $x_j$ 使 $\|Gx_j\|\le C$，$\|e+(F-w_jG)x_j\|\le E$。

在含 $\overline U$ 的开集 $V$ 上，设全纯函数 $\psi$ 取值在单位圆盘，$u_i=\psi(a_i)$ 为实数，$|z-a_i|\le R$ 对 $z\in V$ 成立。若实欧氏法向曲线包含这些点，$\|v_i\|\le B$，则其**归一化宽度**满足
$$
\min_i\prod_{j\ne i}\left|\frac{u_i-u_j}{1-u_i u_j}\right|
\le RBn(1+4ne^{1}C)\,w_k.
$$
节点重合时这个下界允许为零。$C$ 与 $E$ 所需的精度由矩阵束控制，条件中没有节点间距。

## 为何不损失指数

任取复数 $c_i$，令 $W=\sum_i c_i v_i$，$\|W\|\le L$。在极点外写
$$
K(z)=\sum_i\frac{c_i}{z-a_i},\qquad
T(z)y=\sum_i\frac{c_i v_i(y)}{z-a_i},\qquad
M=\max_{\partial U}|K|.
$$
代回法向关系给出[精确恒等式](Passive/RayPencil.lean)
$$
T(z)(b e+(F-zG)x)=bK(z)-W(Gx).
$$
内侧条件给出 $\|T\|\le C(M+L)$。固定 $y$ 后，$T(z)y$ 在无穷远趋零，由[外部最大值原理](Passive/RayMaximum.lean)得同一界延续到 $U$ 外。外侧条件及上式于是给出
$|K(w_j)|\le C(M+L)E+LC$。

乘上 $Q(z)=\prod_i(z-a_i)$ 后得到次数至多 $n-1$ 的多项式。在 $M$ 的取得点外推，二次间距使[第 $j$ 个权重的模](Passive/RayWeights.lean)为 $2\binom{n}{j}/\binom{n+j}{j}\le2$，且 $|Q(w_j)/Q(z)|\le(1+1/n)^n\le e$。由[有理外推](Passive/RayKernel.lean)及小量吸收，
$$
M\le 2ne C((M+L)E+L)\le M/2+(1/2+2ne C)L.
$$
现在将 $K$ 乘以 $(z-a_i)/R$ 及其他节点的圆盘因子消去极点。由[可去奇点和最大值原理](Passive/RayResidue.lean)可在 $a_i$ 处[提取单项](Passive/RayBlaschke.lean)。任意 $k$ 维拟合的 $k+1$ 组坐标线性相关，取模最大的关系系数即可得到[宽度下界](Passive/RayWidth.lean)。实空间到复空间的传递使用同一个综合矩阵的复线性延拓。

## 适用边界

在原文的径向几何中可从 $(1-\tau)z_0$ 取步长 $2\tau z_0$，$\tau$ 为充分小常数乘 $n^{-3}$。外侧点的相对深度在 $\tau$ 与 $2n^2\tau$ 之间。此选择只需多项式长度，未给出命题 23 的较短长度。由一般 Lipschitz 核构造内外两个解及其一致界，仍是独立的证明责任。这里未对系统 B 的真实频率曲线或窗口作出推断。

[有理数复算](verify_ray.py) 检查 1 至 32 个极点的权重、外推及右移矩阵束恒等式。32 个极点的 $\sum_i|c_i/(z-a_i)|/|K(z)|$ 约为 $1.78\times10^{42}$。这个数只用于呈现直接按系数取绝对值会损失多少精度。
