# 法向宽度何时达到长阵列指数？

2026-12-18 · [定理 19](domain.md) 的一个显式充分长度。下文保留其前两条假设和记号，使用单次被动曝光的一维共享平移模型。结论针对法向宽度。若还要换成非负场景风险，仍需原文第三条及固定状态的风险约化。

## 结论

以极角 $\phi$ 写 $F=f/g$ 的像为 $R(\phi)e^{i\phi}$，令 $L=\operatorname{Lip}(\log R)$。对任意固定 $L'>L$，定义
$$
\nu=1+\frac{2}{\pi}\arctan L'\in(1,2).
$$
**命题 23。** 当 $k$ 充分大，
$$
d\ge C_0 k^{2\nu}(1+\log k)^2
\quad\Longrightarrow\quad
k^{-C}e^{-kV_\Omega}\le w_k(d)\le k^C e^{-kV_\Omega}.
\tag{54}
$$
例如 $L<1$ 可选 $L'=1$ 得到三次乘对数平方。一般情形也总能把对数吸收到另一个严格小于 4 的幂次中。常数可依赖 $L'$、两核及区间。

**命题 24。** 若另有 $\sum_j e^{\sigma |j|}(|f_j|+|g_j|)<\infty$，$\sigma>0$，则 $d\ge C_1 k$ 足以得到 (54) 右侧的双边界。这里未给线性比例的精确分界。有限支撑属于这个分支。[相干积分核](coherent.md) 一般有代数尾，不能据此直接采用线性长度。

两命题是纸面推导。命题 23 的关键是直接检验有限窗口，而不经过原文 (46) 的法向差。所需逆估计、切窗及边界比较如下。

## 一、两侧的半轴逆至多损失一个距离因子

写 $A(z)=T(f-zg)$，$G=T(g)$，$a_z(w)=w^{-1}(f(w)-zg(w))$。$\Omega_\pm=(1\pm h)\Omega$，$0<h\ll1$。证明
$$
\sup_{\overline{\Omega_-}}\|T(a_z)^{-1}\|
+\sup_{\zeta\in\partial((1+h/2)\Omega)}\|(\zeta G-T(f))^{-1}\|\le C/h .
\tag{55}
$$
在远离边界的内部紧集，用原文零绕数因子分解及逆的连续性即可。只需处理靠近边界的径向点 $z$。写 $F(w_0)=R_0 e^{i\phi_0}$，$z=(R_0\pm\delta)e^{i\phi_0}$，其中正号在外，负号在内，$\delta\gtrsim h$。取固定充分小 $\kappa>0$，令 $\rho=1\pm\kappa\delta$。分出
$$
b(w)=\frac{f(w)-zg(w)}{w-\rho w_0}.
$$
分子分母绕数相同，$b$ 无零且绕数为零。下面给出对 $\delta,w_0$ 一致的 $\|T(b)^{-1}\|\le C$。

在 $w=w_0 e^{it}$ 的小弧上，去掉固定旋转，分子中的 $F-z$ 为 $\mp\delta+u(t)+iv(t)$，其中 $|u(t)|+|v(t)|\le C|t|$，$v(t)\sin t\ge c t^2$。后者用极角参数双 Lipschitz、正向与极径正下界。分母去掉 $w_0$ 后是 $\mp\kappa\delta+\cos t-1+i\sin t$。两者的实内积下界为
$$
\kappa\delta^2+c t^2-C\kappa\delta |t|-C(\delta+|t|)t^2
\ \ge\ \tfrac12\kappa\delta^2+\tfrac12 c t^2 .
$$
先把混合项用 $\kappa\delta^2/2+C'\kappa t^2$ 控制，再选小 $\kappa$，最后选小弧宽和 $\delta$。分母模平方与 $\delta^2+t^2$ 可比，常数允许依赖 $\kappa$。$g(w)/g(w_0)$ 一致接近 1。故对某个单位复数 $\lambda$，在固定小弧上 $\Re(\lambda b)\ge c_1>0$ 且 $|b|\le C$。弧外分子分母一致远离零，模、模的倒数及 Lipschitz 常数一致有界。

取 $\lambda b$ 的连续周期辐角 $\theta$，小弧上取主值。其在离开半宽小弧后的部分有一致 Lipschitz 界，因而大小也一致有界。用光滑函数 $\xi$ 在半宽小弧上取 0，小弧外取 1，在其间取 $[0,1]$ 值。$U=i\xi\theta$ 一致 Lipschitz，$c_0=e^{-U}\lambda b$ 的实部在整圆一致为正。由 Parseval 和 Cauchy–Schwarz，$U$ 的傅里叶系数绝对和一致有界。按负次、非负次拆开后，
$$
\lambda T(b)=T(e^{U_-})\,T(c_0)\,T(e^{U_+}).
$$
左右因子由相反指数给出有界逆。中间算子和其伴随均因实部正下界而有界下，故可逆且逆一致有界。这个辐角修正避开了奇异点附近的快速变化。

内侧 $a_z=(1-\rho w_0/w)b$，第一因子在左侧精确相乘。外侧 $f-zg=b(w-\rho w_0)$，第二因子在右侧精确相乘。两种单边因子均以几何级数求逆，代价至多 $1/(\kappa\delta)$，即得 (55)。反射符号对应转置，逆界相同。关于带状 Toeplitz 预解式增长的相关结果可参照 [Golinskii、Kupin 和 Vishnyakova](https://arxiv.org/abs/2401.12095)。此处给出了所用两种符号的直接推导，未判定优先权。

## 二、光滑裁窗只有一次 $1/d$ 损失

取实 $\chi\in C_c^\infty(\mathbb R)$，在 $[0,1/3]$ 为 1，在 $[2/3,\infty)$ 为零，在 $[0,1]$ 满足 $\chi(t)+\chi(1-t)=1$ 且值在 $[0,1]$。令 $P_{jj}=\chi(j/(d-1))$，$d\ge2$，故 $Pe_0=e_0$ 且 $P$ 的输出支撑在前 $d$ 格内。对任意圆上 Lipschitz 符号 $a$，
$$
\|[P,T(a)]\|\le \frac{C_\chi\operatorname{Lip}(a)}{d}.
\tag{56}
$$
将 $\chi$ 用实线傅里叶反演表示。每个对角旋转 $\operatorname{diag}(e^{ij\tau/(d-1)})$ 共轭 Toeplitz 算子使符号旋转相同角度，差范数不超过 $\operatorname{Lip}(a)|\tau|/(d-1)$。对 $|\widehat\chi(\tau)|$ 积分即得。反演可先对有限支撑向量逐项作，再由统一界延拓。

内侧以 (55)、(56) 做[原文](domain.md)的左右切分。对补零输入 $x$，$X=\|x\|, Y=\|T_d(a_z)x\|$，左右相加得
$hX\le2C(Y+D X/d)$。所以 $d h\ge4CD$ 时 $\|T_d(a_z)^{-1}\|\le4C/h$。固定首项为 1 的双线性左法向 $v_d(z)$ 遂在 $\overline{\Omega_-}$ 邻域全纯，范数至多 $C/h$，在 $I$ 上至多常数。下文把它右补零。

## 三、同时检验全部接近相消的组合

取 $\Gamma=\partial((1+h/2)\Omega)$ 及外域上有界全纯的 $B$，$\|B\|_\infty\le1$。记
$$
r_\zeta=(\zeta G-T(f))^{-1}e_0,\qquad
b_B=\frac1{2\pi i}\int_\Gamma B(\zeta)\,P G r_\zeta\,d\zeta .
$$
由 (55)，$\|b_B\|\le C/h$。因为 $v_d^\top A(z)P=0$，故精确地有
$$
(\zeta-z)v_d(z)^\top P G r_\zeta
=1+v_d(z)^\top[P,A(z)]r_\zeta .
\tag{57}
$$
因此误差 $E_B(z)=v_d(z)^\top b_B-B(z)$ 在 $\overline{\Omega_-}$ 上满足
$$
\|E_B\|_\infty\le\frac{C(1+|\log h|)}{d h^2}.
\tag{58}
$$
这是将 (57) 除以 $\zeta-z$ 后用 Cauchy 公式。两条缩放曲线均在任意半径 $r$ 圆盘内有至多 $Cr$ 的弧长，由极角参数双 Lipschitz 得。按距离从 $ch$ 起作二进分层，积分 $|d\zeta|/|\zeta-z|$ 只损失对数。这个估计同时适用于 $B$ 随节点改变的情形。

还需要把 (58) 搬到 $\Omega_+$。置 $\gamma=1/\nu$。在 $\partial\Omega_-$ 上有
$$
1-|\psi_+(z)|\le C h^\gamma,\qquad \psi_+(z)=\psi(z/(1+h)).
$$
证明在外域边界的同角点取局部对数坐标，平移到该点为零。域在图 $x=\log R(y+\phi)-\log R(\phi)$ 左侧，包含于以负实轴为中心、半角 $\pi/2+\arctan L$ 的扇形。用 $L'$ 稍微扩大，$r^\gamma\cos(\gamma\vartheta)$ 在扩大扇形内正调和，$\vartheta$ 从负实轴起算。在固定小圆上的原扇形内有统一正下界。Green 函数 $-\log|\psi_+|$ 在这块邻域无极点、在域边界为零，且在小圆与域相交的部分一致有界，因所有外域只是同一域的缩放。最大值原理给出上界。内侧同角点在此坐标中距原点 $O(h)$，即得结论。

取 $h=k^{-\nu}$。原文 (48) 的每个 Blaschke 因子在内边界模至少 $1-C h^\gamma$，至多 $k+1$ 项的乘积仍有一致正下界。用 (48) 对 $E_B$ 插值。其核在 $|z-\zeta|<ch$ 时由 Cauchy 导数估计至多 $C/h$，以外至多 $C/|z-\zeta|$。再次利用弧长分层，插值函数在外域范数至多 $C(1+|\log h|)^2/(d h^2)$。于是沿用原文的外域检验范数 $L(c)$，对任意至多 $k+1$ 个节点和任意组合，
$$
L(c)\le \frac C h\left\|\sum_i c_i v_d(z_i)\right\|
+\frac{C'(1+|\log h|)^2}{d h^2}L(c).
$$
在 (54) 的长度下末项至多为左侧一半。此处没有出现 $\sum|c_i|/L(c)$。故原文 (49) 成立且可取显式因子 $h/(2C)$。因 $kh\le1$，沿用原文第 5 节的节点乘积上下界和归一化即得 (54)。若只想用 Koebe 的全局平方根估计，取 $\nu=2$ 也成立。

## 四、指数尾为何允许线性长度

只在固定内段 $I$ 上比较法向。此处有限截面逆对充分大 $d$ 一致有界。对去掉首项后的方程 $T_d(a_z)^\top x_d=b_d$，用 $D_\tau=\operatorname{diag}(e^{\tau j})$ 共轭。指数尾假设给共轭前后算子差至多
$\sum_j |(a_z)_j|(e^{\tau |j|}-1)=o(1)$，对 $z,d$ 一致。固定充分小的 $\tau>0$，共轭后逆仍一致有界，且右端来自首行，$\|D_\tau b_d\|$ 一致有界。故 $\|D_\tau x_d\|\le C$。利用原文 (46) 在固定内域的收敛，逐项取极限得半轴解也满足同一加权界。半轴解截断后尾长至多 $C e^{-\tau d}$，代入有限方程再用一致逆界，法向差和单位法向差均至多 $C'e^{-\tau d}$。

最佳宽度对曲线的一致距离是 1-Lipschitz。有限坐标补零后可把任意比较空间正交投回，宽度不变。因此任取 $C_1>V_\Omega/\tau$，当 $d\ge C_1 k$ 时截断误差相对于半轴下界趋于零。与半轴 (44) 合并即证命题 24。

## 核验边界

[Cutoff](../proofs/Passive/Cutoff.lean) 的 localized 在任意域的线性空间上证明 (57) 的代数部分，finite_inverse 与 relative 验证两次吸收。逆分解、连续函数估计、积分、保形比较、节点乘积定理与极限尚未在 Lean 中证明。

[复算](../proofs/verify_cutoff.py) 在扩大但仍有限的矩阵上检验 (57)，采用非负 $1/j^2$ 双侧尾、实与非实 $z$，另核验 Hermitian 伴随。24 例中若误用共轭法向，最大恒等式偏差约 1.24。有限算例使用余弦过渡，仅检查裁窗代数，不承担半轴收敛、无限光滑性或幂次的证明。
