# 两种角度分布与式 (8) 的积分证明

[定理 13](../normal-energy/README.md) 使用一组区间样本与一组边界样本。以下给出 Lean 4.24.0 中采用的证明。它绕过了对矩阵多项式行列式的逐项积分，直接计算一组位置固定的混合积分。

## 任意两族同时正交的多项式

设 $A$ 是 $n$ 阶复矩阵，$q_j(z)=\sum_{i=0}^{n-1} A_{ji}z^i$。设 $X,Y$ 是同一测度空间上的两个复值函数。各列的输入参数独立，均服从这个测度。假定 $q_j\overline{q_k}$ 对两种像测度都可积，且

$$
\int q_j(X)\overline{q_k(X)}=\delta_{jk}L_j,\qquad
\int q_j(Y)\overline{q_k(Y)}=\delta_{jk}.
$$

列集 $S$ 取 $X$，余列取 $Y$。设 $V(S)$ 为 $\prod_{i<l}|z_l-z_i|^2$ 对该组列的乘积测度积分。则

$$
|\det A|^2 V(S)=\sum_{\sigma\in\mathfrak S_n}\prod_{i\in S} L_{\sigma(i)}.
$$

[DetIntegral](Passive/DetIntegral.lean) 的 diagonal_integral 将列值行列式乘上其共轭。两次排列不同就有一列内积为零。排列相等时符号的平方为 1。每一项的可积性由独立坐标的乘积可积性给出。[Mixed](Passive/Mixed.lean) 的 factor 通过 Vandermonde 行列式得到上式左边。取空集得 $|\det A|^2 V(\varnothing)=n!$，可安全作除法。

[Assignment](Passive/Assignment.lean) 将任意两组等势列之间的双射延拓成全排列，证明右端只依赖列数。对所有 $j$ 元集求和，每个排列给同一个初等对称多项式。故 [eight](Passive/Mixed.lean) 对每个集合 $S$，包括空集和全集，证明

$$
[z^{|S|}]\prod_{i<n}(1+L_i z)
=\binom n{|S|}\frac{V(S)}{V(\varnothing)}.
$$

这个证明也适用于椭圆上已构造出同时正交基的情况。一般广义谱到该基的构造仍须补证。

## 纯错位相机

[CircleLaw](Passive/CircleLaw.lean) 取 $(0,\pi]$ 上归一化 Lebesgue 概率。$Y(\theta)=e^{2i\theta}$，因此整数频差非零时指数函数积分为零。对任意实正交基，将其向量用作 $A$ 的行，圆上 Gram 矩阵即单位矩阵。

[ArcIntegral](Passive/ArcIntegral.lean) 取 $X(\theta)=-(a+b)/2-(b-a)\cos\theta/2$，使特征函数直接对应法向 $((-t)^i)_{i<n}$。取连续 Gram 算子的特征向量作行，区间上的对角元恰为降序特征值。负号来自法向约定。将两块同时反射保留距离，圆的均匀分布也保持不变。Lean 的 equation8 直接使用负区间，反射回正区间的释义在本文给出。

shift_integral_limit 将式 (8) 送入部分积、单项分位数和传感器风险证明，覆盖 $0<k/n\to\alpha<1$ 的内点情形。该定理仍输入实际混合积分比的对数极限和试验二次式的上接触条件。它没有将相机条件替代为假定的谱宽比较。圆周积分描述已采用的欧氏噪声度量，不增加任何物理读数。
