# 椭圆边界扫掠与受限能量

对应[定理 14 的式 (26)–(27)](../normal-energy/satellite.md)，与[区间能量变形](ellipse.md)使用同一个核。这里的 $s$ 已包含通量缩放，$0\le s\le65/256$，$0\le\eta\le1/64$。质量参数 $t$ 表示阵列中读出维数的极限比例，和原文的入射谱比区分开。以下均为被动条件模型下的数学推论。

## 角度与符号

[谱证明](Passive/OvalDomain.lean)的区间点是 $-s$，边界是 $z_\eta(v)=v+\eta\bar v$，$v=\exp(2i\theta)$。同时反射后，点变成 $s$，圆参数变成 $w=-v$，所有相关距离不变。特别不能只反射实区间而保留原来的奇数阶矩符号。[平均法则](Passive/OvalAverage.lean)将 $[0,\pi]$ 上的均匀概率嵌入原角度域 $[0,2\pi]$。一次覆盖足够，比较任意竞争概率时仍允许完整的原参数域。

## 正密度与完全矩条件

令 $r=65/256$。若实数列满足 $|a_1|\le r$、$|a_j|\le 2r^j$（$j\ge2$），则
$$
D_a(w)=1+2\sum_{j\ge1}a_j\Re w^j
$$
连续且 $1/10\le D_a\le19/10$，因为非恒定部分绝对和不超过 $2r+4r^2/(1-r)<9/10$。[密度](Passive/OvalDensity.lean)在 Lean 中以索引 $j-1$ 存放 $a_j$。[角矩](Passive/OvalModes.lean)和[概率构造](Passive/OvalProbability.lean)证明总质量为一，任意正阶的实矩是 $a_j$，虚矩为零。

取 $a_j=P_j(s)/(1+\eta^j)$ 即式 (26)。[交叉势](Passive/OvalCross.lean)把 $z_\eta(w)-s$ 分解为 $w(1-r_1\bar w)(1-r_2\bar w)$，其中 $r_1,r_2$ 是二次方程的两个根。展开后得到
$$
-\log |z_\eta(w)-s|=\sum_{j\ge1}\frac{P_j(s)}j\Re w^j.
$$
因此[式 (27) 的正则部分](Passive/OvalMeans.lean)等于 $\int\log|z_\eta(w)-s|D_{\eta}(s',w)d\sigma(w)$。这里含重根与 $s=s'$，对角线上完整 Green 核仍有对数奇点。

给定任意区间概率 $\mu$，写 $M_j=\int P_j\,d\mu$。对 $0\le t\le1/2$，[补偿分布](Passive/OvalCancel.lean)取
$$
a_j=-\frac{t}{1-t}\frac{M_j}{1+\eta^j}.
$$
同一绝对和界适用。所得外部概率 $\nu$ 同时满足所有正阶的消去方程
$
(1-t)(1+\eta^j)C_j+t M_j=0,\ S_j=0,
$
其中 $C_j+iS_j=\int w^j\,d\nu$。无需假设区间最优分布已经求出。

## 独立检查

[复算脚本](verify_oval_plateau.py)用复距离、257 点全圆求积和 48 个正阶，检查 82 个正则势值、16 份混合补偿概率，并在 54 个边界点源组合上直接积分。在奇点两侧分别令角差为 $\pm\pi u^4$，用 expm1 计算近点差。将积分警告视为失败，最大边界差约 $2.68\times10^{-14}$。离散角频率检查不承担全阶证明。
