# 一列窗外响应的平方和界与降秩临界值

2026-12-18 · [定理 18](../normal-energy/coherent.md) 的有限窗加强。以下把同带交叉系数为零、两个路径共享平移响应、单个左移越界样本、欧氏像素度量当作条件。它们在商用手机上都需要额外证据。没有更换采集方式。

## 结论

$n=d+1\ge2$，$0\le\eta<1$，$z=-(1+\ell\eta)t$。窗内平移矩阵为 $H_{ij}=h_{i-j}$，$0\le i,j<n$。记 $L=H^{-\top}$，$\lambda\|v\|_2\le\|Lv\|_2\le\Lambda\|v\|_2$，$\lambda>0$，$b=H^{-1}(h_{i+1})_{i=0}^{n-1}$。$b$ 可有负项。若
$$
\eta^2\|b\|_2^2\le c^2(1-\eta^2),\qquad 0\le c<1,
\tag{51}
$$
则原像素的左法向唯一到倍数，且对任意一组 $z$ 和任意预算 $k$，
$$
K^{-1} w_k(P)\le w_k(N_{\rm pixel})\le K w_k(P),
\qquad K=\frac{\Lambda(1+c)}{\lambda(1-c)} .
\tag{52}
$$
这里 $w_k$ 作用在归一化后的方向，$P$ 为点采样法向。若 $\lambda,\Lambda,c$ 对各窗一致，则取 $k$ 次根时因子消失。对固定 $\eta>0$，仅以 $\eta^2\|b\|_2^2$ 限制单窗，保证所有窗口和所有 $z$ 唯一法向的临界值为 **$1-\eta^2$**。等号仍保证单窗可逆，统一条件数估计需要留出余量。允许任意严格更大的阈值，就存在一个有限窗口、非负平移核和 $z=0$ 使左法向至少二维。这个临界值没有固定 $H$ 的条件数上限，也没有限定谱比远离零。

在原范围 $0\le\eta\le1/64$，原假设 $\sqrt2\eta\|b\|_1\le c$ 蕴含 (51)。一个实用推论是若相邻大小窗口的 $\|H\|_2$ 与 $\|H^{-1}\|_2$ 均有统一上界 $M,D$，则 $\|b\|_2\le DM$，因为漏入列是大一号窗口第一列删去第一项。因此只需 $\eta DM<\sqrt{1-\eta^2}$。此推论不需要拟合每个远端像素的符号。

## 反对称性消除了一次绝对值求和

令 $P_{-1}=0,P_0=1,P_{j+1}=zP_j-\eta P_{j-1}$，$P^-_j=P_{j-1}$。记 $A=1+\eta\langle P^-,b\rangle$，$B=\eta\langle P,b\rangle$。消除 $H$ 后，所有内列的左法向都是 $aP+d'P^-$，首列再要求 $aB+d'A=0$。故候选为 $AP-BP^-$。由 (42)，它等于 $TP$，其中 $T=I+\eta W_b$。对任意 $x$ 定义
$$
U_{ji}(x)=\mathbf1_{j<i}\eta^j x_{i-j-1},\qquad W_b x=(U(x)-U(x)^\top)b.
$$
指标不满足时直接取零。与直接对 $W_b$ 的各行取绝对值不同，这里先固定输入 $x$，让矩阵作用于泄漏列。设 $w=W_b x$，则
$$
\|w\|_2^2=\sum_{j<i}U_{ji}(w_j b_i-b_j w_i),\qquad
\sum_{j<i}(w_j b_i-b_j w_i)^2
=\|w\|_2^2\|b\|_2^2-\langle w,b\rangle^2 .
$$
第二式是经典的 [Lagrange 恒等式](https://mathworld.wolfram.com/LagrangesIdentity.html)。Cauchy 不等式及逐行截断给
$$
\|W_b x\|_2^2\le\|b\|_2^2\sum_{j=0}^{n-1}\eta^{2j}\sum_{r<n-j-1}x_r^2
\le \frac{1-\eta^{2n}}{1-\eta^2}\|b\|_2^2\|x\|_2^2 .
\tag{53}
$$
所以 (51) 给 $1-c\le\|Tx\|_2/\|x\|_2\le1+c$。临界等号时保留 (53) 内的有限窗因子即可。$P_0=1$，故 $TP$ 非零，$A,B$ 不能都为零。原法向为 $LTP$。对任意 $k$ 列合成映射 $D$ 和每点系数 $v$，把 $\|x-Dv\|\le r\|x\|$ 两侧同时经 $LT$ 传递，半径至多扩大 $K$。反过来用逆映射，随后取下确界。这个相对误差对非零射线等同于单位向量误差，因为系数可以随点缩放。

**严格扩大适用域。** 在任意窗口取 $h_0=1,h_1=a=63/64$，其余为零，可整体除以 $1+a$ 归一。$H=I+aS$（省略归一常数），$\|H\|\le1+a,\ \|H^{-1}\|\le1/(1-a)$，$b_i=a(-a)^i$。在 $\eta=1/64$ 时，$\sqrt2\eta\|b\|_1$ 趋于 $63\sqrt2/64>1$，而 $\eta^2\|b\|_2^2\le\eta^2a^2/(1-a^2)<(1-\eta^2)/100$。这是非负、同一个核在任意窗下的例子。

## 常数还能放宽吗

取 $n=2m$，$m$ 为正偶数，$z=0$。此时 $P_{2i}=(-\eta)^i$、$P_{2i+1}=0$。令
$$
S_m=\|P^-\|_2^2=\frac{1-\eta^{2m}}{1-\eta^2},\qquad b=-\frac{P^-}{\eta S_m}.
$$
两个首列条件同时消失，$P,P^-$ 都是法向。此时
$\eta^2\|b\|_2^2=(1-\eta^2)/(1-\eta^{2m})$ 从上方趋于临界值。进一步，仅取三个非零抽头
$$
h_{-2}=1,\qquad h_0=\eta,\qquad h_n=\eta b_{n-1}=\eta^{m-1}/S_m>0 .
$$
窗内 $H=\eta I+(S^\top)^2$ 可逆，$S$ 向右移一格并补零。对 $0\le i<n-2$，$\eta b_i+b_{i+2}=0$，末两行分别为零与 $h_n$。故恰有 $Hb=(h_{i+1})_i$。三抽头同时归一不改变 $b$。两个原像素法向为 $LP,LP^-$。此例要求核随窗口改变，逆范数至少为 $\eta^{-m}$，可由三角逆的最远非零条目读出。它不否定给定统一条件数约束后可能有更大的安全区间。也没有证明该核可由指定 OLED 瞳面实现，更不能由某个 $z$ 的降秩推断谱比的联合最坏风险。

## 核验范围

* [Boundary](Passive/Boundary.lean)、[Fold](Passive/Fold.lean) 证明 (42)、$TP$ 的恒等式和 (53) 最右界。[Wedge](Passive/Wedge.lean) 在实数有限和上证明上述平方和恒等式和反对称矩阵估计。
* [Normal](Passive/Normal.lean)、[Pixels](Passive/Pixels.lean) 的 basis_pair、pixel_line、old_test 覆盖全部列、共享核的逆转置与漏入条件、原充分条件。Dual 用 $L^\top H=I$ 的逐列等式编码，Spill 用 $Hb=h_+$ 编码。[Widths](Passive/Widths.lean) 的 theorem18 证明 (52) 的交叉相乘形式。宽度定义直接用相对误差和至多 $k$ 列。
* [Sharp](Passive/Sharp.lean)、[Taps](Passive/Taps.lean) 的 sharp、singular_pixels 证明对每个更大阈值存在反例，含非负核、窗内转置双射及两个独立原像素法向。有限窗等号推论、相邻窗口推论、两抽头通式和逆范数增长率在本文纸面推导。连续瞳积分估计的独立证明范围见[积分说明](integral.md)。
* [独立有理数程序](verify_leak.py) 检查 240 组反对称矩阵、6 组两抽头全像素与欧氏伴随、15 组抵消列，其中 12 组另查三抽头非负实现。全部为离线标量模型。本篇没有对结果作优先权判断。

## 将宽度传给带噪的固定读数

[PixelRisk](Passive/PixelRisk.lean) 的 pixel_risk 使用[定理 27](common.md)中固定状态的 Regular 条件。记谱比区间为 $[a_0,b_0]$，长度至多 1，$L_0$ 为 Regular 的算子上界，$\tau$ 为其横截和收缩尺度。设
$$
S=\min(b_0-a_0,w_k(P)+\epsilon).
$$
在 (51) 和上述共享列关系下，所有固定读数和任意解码的最优风险满足
$$
\frac{\tau}{6K}S\le J\le\frac{4L_0K}{\tau}S ,
$$
其中 $K$ 同 (52)。证明要求每个合成列 $H_{j+1}-zH_j+\eta H_{j-1}$ 的非零倍数属于实际相机的像空间，允许 $H_{-1}$ 由窗外响应给出。取实际场景基向量即可验证原列模型。pixel_line 因而适用于单位法向。ray_scale 证明每点独立乘非零标量不改变相对宽度，随后将 (52) 截到区间长度，并用固定状态风险界。

这是已知状态推论。单独的漏入能量界并不保证横截性，仍需验证 Regular。对于错位一格的扰动，可用 [regular_shift](Passive/Shift.lean) 从算子和斜率偏差至多 $1/100$ 及相应数值预算推出。

[PixelLimit](Passive/PixelLimit.lean) 证明宽度与已知状态风险的根极限传递。若点采样法向相对宽度和像素噪声半径的 $k$ 次根分别趋于 $q,r$，在共同的 (51) 余量、逆转置双边界及统一 Regular 条件下，原像素最优风险的 $k$ 次根趋于 $\min(1,\max(q,r))$。读数预算只要求趋于无穷，允许噪声项为零。width_rate 单独证明 (52) 的指数推论，无需 Regular。二者均不预设窗口与预算的比例，点采样宽度的极限值由对应光学分支提供。

[PixelProfile](Passive/PixelProfile.lean) 对式 (23) 的 $0\le\eta\le1/64$、$0\le\ell\le1$ 给出该输入。设 $n$ 为像素数，$k<n$ 且 $k/n\to t\in[0,1]$。因 $x\mapsto(1+\ell\eta)x$ 映满缩放区间，点采样法向的相对宽度逐窗等于椭圆分支的 normalWidth。point_profile 在 $t=0$ 调用任意长窗估计，$0<t\le1/2$ 用平台，$1/2<t<1$ 用谱分位导数，$t=1$ 用外推端点。integrated_profile 和 equation42_risk 因而直接以 $q=\exp(-\mathrm{profile}(t))$ 给出宽度和风险根极限。风险入口仍要求列关系、逆转置、泄漏和 Regular 的一致证书，未将这些条件赋予实机。
