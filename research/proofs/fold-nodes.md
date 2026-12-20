# 用区间折叠构造任意条数的法向读数

在 [定理 19](../normal-energy/domain.md) 的单位圆盘坐标下，用实圆盘自同构把端点送到 $0,r$，$0<r<1$。记
$$
\rho(x,y)=\left|\frac{x-y}{1-yx}\right|,\quad
V(r)=\frac{\pi K((1-r)/(1+r))}{K(2\sqrt r/(1+r))}.
$$
[式 (43)](Passive/RayFinite.lean) 以 $D=\operatorname{arctanh}r$ 给出同一个值。这里允许 $r$ 任意接近 1。

## 控制整个区间

[任意节点下界](Passive/RayAmplify.lean) 和 [递归构造上界](Passive/RayNodes.lean) 给出
$$
e^{-kV(r)}
\le \inf_{u_1,\ldots,u_k\in[0,r]}\max_{x\in[0,r]}\prod_i\rho(x,u_i)
\le(k+1)e^{-kV(r)}.
$$
上界使用互异内点，若 $k=2^j$，构造损失至多 2。这里没有断言构造在任意阶精确极小。

取 $s=r/(1+\sqrt{1-r^2})$，$T(x)=(x-s)/(1-sx)$。由[折叠公式](Passive/RayFold.lean)，$T$ 等距送区间到 $[-s,s]$，而 $V(s^2)=2V(r)$。正负配对满足
$\rho(t,u)\rho(-t,u)=\rho(t^2,u^2)$。

* 下界从 $k+1$ 个等距点开始。至少一个与每个节点的距离不小于 $r/(2(k+1))$。因此凭 [粗估计](Passive/RayGrid.lean) 已能得到 $e^{-kV(r)-C(k)}$，损失与 $r$ 无关。若原乘积最大值为 $M$，把节点送到 $T(u_i)^2$ 后的乘积最大值至多 $M^2$。折叠 $j$ 次后再用粗估计，损失变为 $C(k)/2^j$。令 $j$ 增大即得下界。将其用于最大化全部点对距离乘积的 $k+1$ 个点，依次替换单个节点，得到[同时控制所有删一乘积](Passive/RayFekete.lean)的下界。
* 上界递归处理 $[0,s^2]$ 上的 $\lfloor k/2\rfloor$ 个节点，每点 $y$ 提升成 [两点](Passive/RaySplit.lean) $T^{-1}(\pm\sqrt y)$。奇数阶额外放置中心 $s$。由倍增公式和 $r\le 2s$ 迭代得 $V(r)+\log r\le\log 4$。将它用于 $s^2$ 得 $s\le 2 e^{-V(r)}$。所以偶数阶不增加损失，奇数阶最多增至两倍。这个计算从头到尾只需要实数四则运算和平方根来构造节点。
* [区间变化](Passive/RayScale.lean) 若 $0<t<1$、$k(t-r)\le r(1-t^2)$，则把节点和测试点同比送到 $[0,t]$，单因子至多增加至 $e^{2/k}$ 倍。结合上述双边界有 $e^{-kV(t)}\le e^2(k+1)e^{-kV(r)}$。

有限 Blaschke 乘积的极值与复合公式有先例，见 [Gawlik 与 Nakatsukasa §3.3 对 Ng 与 Tsang 的讨论](https://webpages.scu.edu/ftp/egawlik/pdf/GaNa2020.pdf#page=14)。这里证明的是能接入实际矩阵束窗口的有限不等式，未判定优先权。[高精度复算](verify_ray_nodes.py) 覆盖 5 个半径和 9 个条数。在双曲坐标中逐间隙二分求驻点，并比较两端。复算仅作独立检查。

## 如何回到法向宽度

沿用[有限矩阵束](ray.md)的记号。内侧对整个 $\overline U$ 要求同一个解界 $C$。每个谱点的归一条件是 $v_z(e)=1$，且 $\|e\|\le1$。矩阵束有 $d+1$ 行、$d$ 列。

[全纯性](Passive/RayAnalytic.lean) 由增广方程的满射和维数得到。对 $y=b e+(F-zG)x$，
$$
v_w(y)-v_z(y)=(w-z)v_w(Gx).
$$
再为 $Gx$ 解一次，得到右端差商趋于 $v_z(Gx)$。[复线性延拓](Passive/RayExtension.lean) 把这个结论用于每一个实正交补方向。设有全纯映射 $\varphi:\mathbb D\to\overline U$ 使 $[0,t]$ 中的坐标能送回物理谱段，两端间全部内点均可选作读数。在所构造的节点上配对为零时，[逐次除去零点](Passive/RaySchwarz.lean) 和 [实欧氏投影](Passive/RayUpper.lean) 给出宽度上界。

[窗口定理](Passive/RayWindow.lean) 汇总为
$$
\frac{e^{-kV(r)}}{R(1+4(k+1)eC)(k+1)C}
\le w_k\le C e^2(k+1)^2e^{-kV(r)}.
$$
其中 $e$ 在数值因子中表示自然常数，$R$ 是外域相对各节点的距离上界。下界要求原域上的全纯圆盘坐标覆盖 $[0,r]$，并满足[外侧近似解和误差吸收条件](ray.md)。上界使用内域到圆盘的参数化及上述 $t$ 的条件。此有限命题中没有假设法向已解析延拓，[下一步](toeplitz.md)从 Toeplitz 符号证明内外解界。
