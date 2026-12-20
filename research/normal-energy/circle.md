# 单位圆上的自由边界与二次过渡

接续[能量公式 (5)–(11)](README.md)。本篇构造精确分界以前的全部最优测度，推导临界比例、平台指数和平台左侧的首项。用 $E=[a,b]$，$0\le a<b\le1/4$。$\sigma$ 是单位圆均匀概率，$x=\cos\theta$，$\sigma$ 在 $x$ 上的像是 $\omega_{[-1,1]}$。圆周上的测度均取共轭对称，实轴坐标给出的密度按两半圆平分。下文所有质量按区间内总质量 1 计。

## 1　两次扫掠

对区间 $J=[l,r]$ 记反正弦概率为 $\omega_J$。点 $z\notin J$ 扫到 $J$ 上的概率为
$$
d\beta^J_z(t)=\Re\frac{\sqrt{(z-l)(z-r)}}{z-t}\,d\omega_J(t),
\tag{12}
$$
根号取无穷远近似 $z$ 的分支。它与点源对 $J$ 产生的对数势只差常数。为核对这一点，令 $c=(l+r)/2,h=(r-l)/2$，$z=c+h(w+w^{-1})/2,\ |w|>1$。$t=c+h\cos\theta$ 时密度是 $1+2\Re\sum_{j\ge1} w^{-j}\cos j\theta$，即两个正 Poisson 核的平均。对 $\log|t-s|$ 作同一余弦展开，代入得 $U^{\beta_z}(s)=-\log|z-s|+\log|w|$，$s\in J$。特别 $\omega_J$ 的势在 $J$ 为 $-\log(h/2)$。圆周均匀测度扫到 $E$ 得 $\omega_E$，因为原势在 $E$ 为零，且该区间上等势的概率唯一。

指定 $-1\le u\le1$，将来的圆周支撑为 $x\le u$。定义
$$
f(t,x)=\frac{2t}{1-2tx+t^2},\qquad
r_u(t)=\frac{1+t}{\sqrt{1-2ut+t^2}} .
$$
对每个 $t\in E$，先在圆周上造两份测度
$$
\begin{aligned}
d\nu_{u,t}&=r_u(t)\sqrt{(1-x)(u-x)_+}\ f(t,x)\,d\sigma,\\
d\lambda_{u,t}&=r_u(t)\,d\sigma-d\nu_{u,t}.
\end{aligned}\tag{13}
$$
括号下标 $+$ 表示取正部。两项均非负，因为 $f(t,x)=1/(\zeta-x)$，$\zeta=(t+t^{-1})/2>1$，$t=0$ 用连续极限。对 $-1<u\le1$，将 $\nu_{u,t}$ 写在 $[-1,u]$ 上，可直接验得
$$
\nu_{u,t}=r_u(t)\omega_{[-1,u]}-\beta^{[-1,u]}_{\zeta}.
\tag{14}
$$
事实上 $\sqrt{(\zeta+1)(\zeta-u)}=r_u(t)(\zeta-u)$。故 $\nu_{u,t}$ 质量为 $r_u(t)-1$，$\lambda_{u,t}$ 质量为 1。$u=-1$ 时后者为 $\sigma$。$u=1$ 时后者为 Poisson 核 $(1-t^2)/(1-2tx+t^2)$ 乘 $\sigma$，其边界势与点 $t$ 相同，如展开圆对数级数即可验证。

再把 $\lambda_{u,t}$ 用 (12) 扫回 $E$。记这个概率转移为 $K_u$，令
$$
\mu_u=K_u\mu_u,\qquad
\rho(u)=\int r_u\,d\mu_u,\quad
\nu_u=\int\nu_{u,t}\,d\mu_u(t),\qquad
\lambda_u=\rho(u)\sigma-\nu_u.
\tag{15}
$$
这里的算子作用在测度上。$E$ 与圆分离，(12) 的正密度在紧集上有统一正下界 $\delta$。所以每份转移都含公共部分 $\delta\omega_E$。对等质量输入，新总变差距离至多为原距离的 $1-\delta$ 倍。这给出唯一不动点和迭代算法。由 (13) 的连续性，$\mu_u$ 随 $u$ 总变差连续。

## 2　验证最优性，推导指数

$\mu_u$ 是 $\lambda_u$ 在 $E$ 上的扫掠。因此 $\xi=\mu_u+\nu_u$ 的势在 $E$ 为常数 $V_E$，因为 $\xi=\mu_u-\lambda_u+\rho\sigma$。在圆周上，共轭配对后其势为
$$
V(x)=-\tfrac12\int\log(1-2tx+t^2)\,d\mu_u(t)
-\tfrac12\int\log(2|x-y|)\,d\nu_u(y).
\tag{16}
$$
由 (14) 和区间等势性质，$V$ 在 $[-1,u]$ 为常数 $V_C$。对 $x>u$，有
$$
V'(x)=\frac12\sqrt{\frac{x-u}{x+1}}\int r_u(t) f(t,x)\,d\mu_u(t)>0 .
\tag{17}
$$
具体地，$\int(x-y)^{-1}d\omega_{[-1,u]}(y)=1/\sqrt{(x+1)(x-u)}$。将 (14) 的第二项用 (12) 代入，对 $(x-y)^{-1}(\zeta-y)^{-1}$ 作部分分式分解，(16) 第一项的导数恰好抵消无根号项，剩下 (17)。端点 $u=-1$ 用极限。

所以对具有相同两块质量的任意竞争测度，能量展开中的线性项非负，二次项是零质量差测度的非负能量。这证明 (15) 给出唯一解。$-1<u\le1$ 时 $\nu_u$ 的支撑恰好是 $x\le u$，因为 $\mu_u$ 对 $t>0$ 有正质量。两个 $u$ 不可能给出相同的 $\rho$，否则违反唯一性。连续性加上 $\rho(-1)=1$、$\rho(1)>1$ 得严格递增。$u=1$ 时 $\nu_1$ 的密度在 $x=1$ 降至零，$\lambda_1$ 即 Green 平衡概率的 Poisson 扫掠。由主文 (11)，$\rho(1)=\rho_*$。此后只需增加均匀圆质量。

由主文 (7) 的导数，指数为两势之差
$$
Q(\rho(u))=V_E-V_C .
$$
为避开对数奇点，可以分别用两段反正弦概率平均等势值，得到
$$
\begin{aligned}
V_E&=-\log\frac{b-a}{4}
-\frac12\int\!\!\int\log(1-2tx+t^2)\,d\omega_E(t)\,d\nu_u(x),\\
V_C&=-\int\log\frac{1+t+\sqrt{1-2ut+t^2}}{2}\,d\mu_u(t)
-\frac{\rho(u)-1}{2}\log\frac{1+u}{2}.
\end{aligned}\tag{18}
$$
第二式使用 $\omega_{[-1,u]}$，第一项由 $\int\log(A+B\cos\theta)d\theta/\pi=\log((A+\sqrt{A^2-B^2})/2)$（在 $[0,\pi]$，$A>|B|$）得到。$u\downarrow-1$ 时 $r_u-1=O(1+u)$，故最后一项趋零。此时 $\mu_{-1}=\omega_E$，$Q(1+)=-\log((b-a)/4)+\int\log(1+t)d\omega_E(t)$，即主文 (2) 的短阵列值。

## 3　平台的解析值

在圆盘中，扫到圆周后的 Green 核为 $\log|(1-st)/(s-t)|$。作变换 $y=(1+t)/(1-t)$，区间变为 $[A,B]$，核变为 $\log|(y+z)/(y-z)|$。令 $\Omega$ 是 $[A^2,B^2]$ 上的反正弦概率。在变量 $y$ 中取
$$
d\mu_*(y)=\frac{\rho_*}{y}\,d\Omega(y^2),\qquad
\rho_*^{-1}=\int x^{-1/2}d\Omega(x).
\tag{19}
$$
这里 $d\Omega(y^2)$ 表示把 $\Omega$ 经开平方推前。其 Green 势对 $z$ 的导数是 $2\rho_*\int (x-z^2)^{-1}d\Omega(x)$，内部取主值为零。可先从上半平面求导再取实部，导数在区间内部的紧子段上一致趋零，因为反正弦 Cauchy 变换为平方根倒数。原势在端点也连续，由反正弦密度可积的对数奇点得到。于是全段等势，证得极小性。密度 (13) 在 $u=1$ 时的峰值恰为 $\int y\,d\mu_*=\rho_*$，与 (15) 一致。

令 $m=A/B,m'=\sqrt{1-m^2}$。由 (19) 的归一化积分，
$$
\rho_*=\frac{\pi B}{2K(m')}.
$$
Green 势在 $z=0$ 为零，从 0 积至 $A$ 得
$$
Q_\infty=2\rho_*\int_0^A
\frac{dz}{\sqrt{(A^2-z^2)(B^2-z^2)}}=\pi K(m)/K(m').
$$
这也求出了[前文乘积极限](../shared-readouts/width.md)中的 $q_\infty=\exp(-Q_\infty)$。Green 核与极小 Blaschke 乘积的关系已有[专门研究](https://www.math.vanderbilt.edu/saffeb/texts/193.pdf)，这里还需要约束开始生效的位置及其左边的解。

## 4　平台边缘为什么没有一阶折角

记 $h=1-u$。关键是 (13) 中两项的一阶变化抵消。取 $D_t=(1-t)^2/(2t)$，$t=0$ 时按无穷处理，$y=1-x$。有
$$
\frac{d\lambda_{1-h,t}}{d\lambda_{1,t}}
=(1+h/D_t)^{-1/2}
\left[1+\frac{y-\sqrt{y(y-h)_+}}{D_t}\right].
\tag{20}
$$
这里 $d\lambda_{1,t}=r_1(t)D_t/(D_t+y)\,d\sigma$。对 $y>0$，中括号的一阶项为 $h/(2D_t)$，恰好抵消前面的一阶项。又 $0\le y-\sqrt{y(y-h)_+}\le h$，$D_t$ 一致远离零。故差商对 $t$ 一致有界且在每个 $y>0$ 一致趋零。积分并用 (15) 的收缩性得
$$
\|\mu_{1-h}-\mu_1\|_{\rm TV}=o(h).
$$
因此
$$
\rho_*-\rho(1-h)\sim hD_*/2,\qquad
D_*=\int\frac{r_1(t)}{D_t}d\mu_*(t)
=\rho_*\frac{A^2+B^2-2}{4}.
\tag{21}
$$
最后一步用 $1/D_t=(y_{\rm Cayley}^2-1)/2$ 和 (19)。

圆周上势的均值为零。用 (17) 对超出等势值的部分交换积分，
$$
-V_C=\frac1{2\pi}\int_u^1\arccos x\sqrt{\frac{x-u}{x+1}}
\int r_u(t) f(t,x)\,d\mu_u(t)\,dx
\sim\frac{D_* h^2}{16}.
\tag{22}
$$
因为内积分一致趋于 $D_*$，外部的两根号给 $\sqrt{(1-x)(x-u)}$，其积分为 $\pi h^2/8$。

最后 $J=V_E+(\rho-1)V_C$，$Q=V_E-V_C$，故由主文 (10) 得 $J'=2V_C$。由 (21)–(22)，$J-J_\infty=O((\rho_*-\rho)^3)$。因此
$$
\boxed{\displaystyle
Q(\rho)-Q_\infty\sim-\rho_* V_C
\sim \frac{(\rho_*-\rho)^2}{A^2+B^2-2}.}
$$
[独立的 Lean 证明](../proofs/quadratic.md)避开了显式平衡密度和对 $J$ 求导。圆弧上两个势的互易性直接给出指数差的双边界，五次变形则给出 (21) 中需要的三阶矩。

这说明从指数的数值上很难用有限阵列直接定位平台起点，左侧二次偏离可以比有限长度修正项还小。上述结论给的是先取长序列极限再逼近临界比例的次序，[分位点法 §4](readout.md)另外证明了一段可同时逼近的范围。

## 5　适用域之外的检查

若 $a=b$，光谱先验已经给出答案，反正弦区间和本推导同时退化。若去掉亮度下界，前文的根互换例会在全图上造成歧义，能量问题仍有解，却不再代表光谱风险。若改变读数噪声范数，只要有限维等价常数对 $k$ 次根趋于 1，(1) 的指数保持。指数级放大则不能这样处理。有限尺寸和数值复核见[独立验证](verification.md)。
