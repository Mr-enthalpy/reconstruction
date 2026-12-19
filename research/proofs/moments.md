# 任意感光概率下的交叉核二阶误差

沿用[命题 28](../normal-energy/moment.md)的条件。$\mu$ 允许原子，$|u|\le h\le1/4$ 几乎处处，$r=\int u^2\,d\mu>0$，$s=\int u\,d\mu$，$z=\int u^3\,d\mu/r$。用原文的 $T,D,P,B$，Lean [equation61](Passive/MomentExpansion.lean) 给出

$$
\sum_{m\in\mathbb Z}|T_m-D_m-zP_m+sB_m|\le140h^2 .
$$

同一上界适用于这个差核的任意矩形截窗的欧氏算子范数。原文的 $148h^2$ 随即成立。常数未证最优。$r=0$ 时仍有[未除以二阶矩的恒等式](Passive/PixelIntegral.lean)，不从中定义第三矩与第二矩之比。

## 在相邻级次取差之前估计

记 $\Delta b_m=b_{m-1}-b_{m+1}$，$I_j=\operatorname{sinc}^2(j+u)$，$f=I_0$。由[场的整数平移恒等式](Passive/Fringe.lean)，去除均值项的被积函数等于 $\Delta[(u+j-s)I_j]$。写 $I_j=\mathbf1_{j=0}+u^2a_j(u)$，则式 (60) 的 $J_m$ 可写为 $\Delta[(u+j)a_j(u)]$。[equation60](Passive/MomentAverage.lean) 用这种形式证明加权被积函数可积且积分等于 $T_m$。在 $u=0$ 取 $a_0(0)=-A$，其中 $A=\pi^2/3$。

定义 $b_j=1/j$，$b_0=0$，$\omega_j=b_j^2$ 但 $\omega_0=1$。另取 $p_0=e_0=-A$，非零处 $p_j=-\omega_j$，$e_j=\omega_j$。于是 $D=\Delta b$，$P=\Delta p$，$B=\Delta e$。下面的[逐级误差](Passive/MomentTail.lean)用同一个常数覆盖零点和两翼，

$$
\left|(u+j-s)I_j-(u-s)\mathbf1_{j=0}
-u^2 f b_j-u^2(up_j-se_j)\right|
\le9h^2\omega_j u^2 .
$$

在中心，[正弦余项](Passive/MomentSinc.lean)给出 $|f-1|\le5u^2$ 和 $|f-1+Au^2|\le(9/2)|u|^3$，乘 $|u-s|\le2h$ 即得。非零处令 $v=u/j$，误差绝对值内部恰等于

$$
u^2\omega_j\left[(u+s)(1-f)+fv
\left(\frac{u}{1+v}+\frac{s(2+v)}{(1+v)^2}\right)\right].
$$

两项依次至多 $10h^3,6h^2$。对级次取差后再将 $fD$ 换回 $D$，利用 $|D_m|\le\omega_{m-1}+\omega_{m+1}$，常数变为 $9+5=14$。一次项均值为零。积分并除以 $r$ 后，三次项产生 $z$。整个过程没有用 $\sum|b_j|$。

[绝对和证明](Passive/MomentWeight.lean)在望远镜求和的上界中扣掉经过零点时多算的 1，使任意有限子集的 $\omega$ 和至多 5。两次平移给出 $14\cdot10=140$，同一估计控制矩阵的每一行与列。

## 从两个奇分量读取矩参数

对 $m=1,2$，各自的两侧权重和为 $5/4,10/9$。若 $Y_m=(T_m-T_{-m})/2$ 的两个读数各含至多 $\delta$ 的附加误差，[readout](Passive/MomentReadout.lean) 将上述逐级界直接代入原文的二元逆，得到

$$
\max(|\hat s-s|,|\hat z-z|)\le35h^2+2\delta .
$$

这里要求已分离的交叉核可测，无法据此推断未知相干系数下的原始图能给出同样的读数。[独立复算](verify_moments.py)直接使用原始 sinc 乘积，含非对称且均值为零、中心有原子以及偏心单点的响应，共检查 25 组概率、1625 个级次和 100 对含噪读数。
