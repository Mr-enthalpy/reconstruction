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

目前证明的是式 (27) 所给级数的恒等式。还需建立椭圆边界扫掠及能量平台的对应，证明核变形对最小能量的一致控制，再与[端点系数](Passive/Threshold.lean)相接。
