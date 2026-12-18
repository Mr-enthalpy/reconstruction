# 读数比例趋于一时的直接证明

在[纯错位相机](../normal-energy/README.md)的同一条件下，令 $n$ 为像素数，$1\le k<n$ 为固定读数预算，$m=n-k$。记 $s_{n,k}=\sqrt{\lambda_{k+1}}$，其中 $\lambda$ 是有符号单项式在反正弦概率下的降序 Gram 谱。对 $0\le a<b\le1/4$ 定义

$$
H_{a,b}(z)=\operatorname{arccosh}\frac{2z+a+b}{b-a},\quad z\ge0 .
$$

[下界](Passive/NearLower.lean)和[上界](Passive/NearFull.lean)对任意 $0\le h<1$ 同时给出

$$
\frac{e^{-nH_{a,b}(1)}}{4n^3}\ \le s_{n,k}\ \le
4n^3 \exp\{m H_{h,1}(1)-k H_{a,b}(h)\}.
$$

$H$ 在 Lean 中用 $\log(w+\sqrt{w^2-1})$ 定义。先固定 $h$ 令 $k/n\to1$ 且 $k\to\infty$，则 $m/k\to0$，再令 $h\uparrow1$。因此

$$
-\frac{\log\lambda_{k+1}}{2k}\to H_{a,b}(1).
$$

[ExteriorLimit](Passive/ExteriorLimit.lean) 和 [FullLimit](Passive/FullLimit.lean) 已将此极限证明接到非负错位场景和固定读数风险。像素噪声半径的 $k$ 次根趋于 $r$ 时，风险的 $k$ 次根趋于 $\min(1,\max(r,e^{-H_{a,b}(1)}))$。包括 $m$ 无界但 $m=o(k)$。没有以平台公式或 $Q$ 的端点连续性作输入。$k=n$ 时没有第 $k+1$ 个谱值，且全图无噪风险为零，不能套用此式。

## 有限不等式的证明

令 $A=(a+b)/(b-a)$，$B=2/(b-a)$，$W_j(z)=T_j(A+Bz)$。$T_j$ 是第一类 Chebyshev 多项式。$W_j$ 在 $[-b,-a]$ 上模不超过 1。当 $z\ge h$ 时，$W_j(z)\ge \exp(jH_{a,b}(h))/2$。

[Exterior](Passive/Exterior.lean) 从递推验证余弦和双曲余弦恒等式。由 $A\ge1,B\ge0$，$W_0$ 与 $W_1-W_0$ 的系数非负。递推可写成

$$
W_{j+2}-W_{j+1}=(W_{j+1}-W_j)+2(A-1+Bz)W_{j+1},
$$

故 $W_j$ 的每个系数都介于零和 $W_j(1)$ 之间。[Expansion](Passive/Expansion.lean) 证明任意次数小于 $n$ 且在 $[-b,-a]$ 上模至多 $M$ 的多项式可写成 $W_0,\ldots,W_{n-1}$ 的线性组合，权重模至多 $2M$。因此每个单项式系数的模至多 $2nM e^{nH_{a,b}(1)}$。对第 $k+1$ 个单位特征向量，区间上一致界可取 $M=2n s_{n,k}$，再用向量范数不超过 $n$ 倍的最大系数即得下界。

[Intersection](Passive/Intersection.lean) 在前 $k+1$ 个特征向量张成的空间与 $W_k$ 乘上次数小于 $m$ 的多项式空间之间寻找非零交点。维数之和为 $n+1$，故存在系数向量 $v\ne0$ 对应于 $W_k p$，其平均平方至少为 $s_{n,k}^2\|v\|^2$。在 $[h,1]$ 上，直接用单项式绝对值求和有 $|W_k p|\le n\|v\|$。因此

$$
|p|\le 2n\|v\|e^{-k H_{a,b}(h)}.
$$

把前面的系数界用在反射多项式 $p(-z)$ 及区间 $[-1,-h]$，再对 $m$ 个单项式求和，得到 $|z|\le1$ 的实轴上

$$
|p(z)|\le 4nm^2\|v\|e^{mH_{h,1}(1)-kH_{a,b}(h)}.
$$

回到原区间用 $|W_k|\le1$ 即得上界。这里的实轴外推仅用于证明，物理观测依旧只在原谱比区间内。
