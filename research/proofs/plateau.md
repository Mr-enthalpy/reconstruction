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

## 截断能量和全部竞争概率

写 $\sigma$ 为角度均匀概率。令 $w,v$ 为两个单位复数。由
$
|z_\eta(w)-z_\eta(v)|=|1-w\bar v|\,|1-\eta wv|
$
引入
$
H_r(w,v)=-\log|1-rw\bar v|-\log|1-r\eta wv|,\quad 0<r<1.
$
展开[两个因子](Passive/OvalWall.lean)，对任意边界概率 $\nu$ 取双积分，得[非负角矩系数](Passive/OvalWallMean.lean)
$
\iint H_r\,d\nu\,d\nu=\sum_{j\ge1}r^j E_j,\qquad
E_j=\frac{(1+\eta^j)C_j^2+(1-\eta^j)S_j^2}{j}.
$
即使 $\nu$ 不共轭对称，这一步也不丢弃正弦项。

记 $K_n$ 为椭圆边界距离的负对数截顶到 $n$，重合处取 $n$。[两侧比较](Passive/OvalAbel.lean)给出
$
K_n\le H_r+4(1-r)e^n,\qquad
H_r\le K_m-2\log r\quad(e^{-m}\le(1-r)^2).
$
第一式来自距离乘积变化不超过 $4(1-r)$，第二式分别对两个因子用 $r|1-u|\le |1-ru|$ 和 $1-r\le |1-ru|$。固定有限项集后令 $r\uparrow1$，第二式把所有有限部分和压到共同上界之下。再固定 $n$ 用第一式反推，得到[精确等价](Passive/OvalCaps.lean)
$
\left[\forall n,\ \iint K_n\,d\nu\,d\nu\le B\right]
\ \Longleftrightarrow\
\left[\exists W\le B,\ \sum_{j\ge1}E_j=W\right].
$
不要求概率有密度，不对带原子的分布直接使用实数的 $\log 0$。

**边界上的式 (26)。** 对单个点源 $s$ 固定测试角 $w$，在另一角上用 $D_\eta(s,\cdot)d\sigma$ 积分。其精确矩使 $H_r$ 的积分变为 $\sum_{j\ge1} r^j P_j(s)\Re(w^j)/j$，在 $r=1$ 仍绝对收敛。[径向极限](Passive/OvalPoint.lean)和上述两侧比较证明[逐点边界等势](Passive/OvalSweep.lean)
$
\lim_{n\to\infty}\int K_n(w,v)D_\eta(s,v)\,d\sigma(v)
=-\log|z_\eta(w)-s|.
$

## 哪些误差保留在外部能量里

令 $C$ 为内外两份概率之间的负对数交叉能量，$R$ 为式 (27) 正则部分在 $\mu\otimes\mu$ 上的积分，$W=\sum E_j$ 有限。由[逐阶配方](Passive/OvalSquares.lean)
$
2t(1-t)C+(1-t)^2W-t^2R
=
\sum_{j\ge1}\frac1j\left[
\frac{\big((1-t)(1+\eta^j)C_j+tM_j\big)^2}{1+\eta^j}
+(1-t)^2(1-\eta^j)S_j^2\right].
$
这是任意竞争分布面对同一 $\mu$ 时要付出的能量差。正弦偏差在每一阶单独计价，余弦偏差则以与内部分布矩的组合计价。这里的误差是变分竞争量，不能直接解释为设备标定残差。

## 受限能量与广义谱平台

记 $V_\eta(I)$ 为式 (27) 在区间 $I$ 上的概率能量下确界，形式定义采用所有截断高度的共同上界之下确界。记 $F(t)$ 为[谱极限](Passive/OvalLaw.lean)中的受限能量，内外两块质量分别是 $t,1-t$。[截断拆分](Passive/OvalSplit.lean)和[双向坐标推送](Passive/OvalProject.lean)证明有界正则项可以移到积分外单独比较，截断高度移动一层足够。内外两块严格分离，交叉项从有限高度开始完全等于未截断值。

[平台定理](Passive/OvalPlateau.lean)给出
$
F(t)\ge t^2 V_\eta(I)\quad(0\le t\le1),\qquad
\boxed{F(t)=t^2 V_\eta(I)\quad(0\le t\le1/2).}
$
下界对所有竞争概率成立。上界对每份内侧概率构造前述补偿概率，再取下确界，无需预设平衡概率及其可微性。$t=0$ 单独处理。

对 $d_i+2\to\infty$ 且 $k_i/(d_i+2)\to t\in(0,1/2]$，[广义谱定理](Passive/OvalSpectral.lean)证明
$
\frac{-\log\lambda_{k_i}}{2k_i}\longrightarrow V_\eta(I).
$
这里 $\lambda$ 取 Lean 中的零基序号，来自具体的 [Oval.spectrum](Passive/OvalGram.lean)。式 (7) 已证 $F$ 在 $(0,1)$ 可微。在接触点 $F(s)-s^2V_\eta(I)$ 取得局部最小值，故 $F'(t)=2tV_\eta(I)$，这也覆盖 $t=1/2$。相同阵列序列上减去 $\eta=0$ 的极限，直接得到[有限强度翻号判据](ellipse.md)对应的充分长阵列严格谱比较。临界处对固定正 $\eta$ 且 $12000\eta\le g$，谱指数差最终小于 $-\eta^2g/4$。

## 读出比例趋零及不收敛的阵列

令 $n=d+2$ 表示传感器窗口长度，$\lambda_k(n)$ 使用零基序号。式 (23) 正文的物点数是这里的 $d+1$。固定区间 $I$ 和副路强度。由[归一化坐标](Passive/OvalPrefix.lean)和[几何尾界](Passive/OvalTail.lean)，长窗口的前 $n$ 项完全保留短窗口，余项范数至多 $T_n=4\cdot 2^{-n}$。对 $0\le k<n\le N$，[有限增量定理](Passive/OvalInterlace.lean)给出
$
0\le\lambda_k(N)-\lambda_k(n)\le T_n^2=4^{-d}.
$
下界用补零嵌入与极小极大原理。为证上界，把长向量按坐标拆成 $(p,r)$，让 $p$ 垂直于短窗前 $k$ 个主方向。设短窗内积为 $w$，长窗内积为 $v$，$L=\lambda_k(n)>0$。在每个采样角有 $|v-w|\le T_n\|r\|$，于是
$
L v^2\le(L+T_n^2)(w^2+L\|r\|^2).
$
积分后用 $\int w^2\le L\|p\|^2$，再用极小极大原理。这里的绝对误差不保证每个微小特征值都有较小的相对误差。

取 $k\to\infty$，最终 $d\ge2k$，无需比例收敛。下界用 $2k+2$ 的参考窗。上界选固定整数 $M\ge2$ 使 $4^{-M}<e^{-2V_\eta(I)}$。实际窗口更短时直接用单调性，更长时用增量界，故
$
\lambda_k(2k+2)\le\lambda_k(d+2)\le\lambda_k(Mk+2)+4^{-Mk}.
$
两侧取 $k$ 次根，得到[统一单项谱极限](Passive/OvalLong.lean)。这覆盖 $k/(d+2)\to0$，没有对零质量使用含 $1/t$ 的公式。

## 从广义谱到式 (24)

记 $W_T(k,n)$ 为归一化迹多项式曲线的相对宽度。对短窗，[积分与点值比较](Passive/OvalWidth.lean)给出
$\sqrt{\lambda_k(n)}/4\le W_T(k,n)\le\sqrt{2n-1}\sqrt{\lambda_k(n)}$。
上界因子在任意长窗下不能直接丢弃。改用截断和补零，分别得到
$W_T(k,n)\le4W_T(k,N)$ 与
$W_T(k,N)\le W_T(k,n)+T_n$。
在两个线性长度的参考窗上夹逼，[宽度极限](Passive/OvalWidthLimit.lean)也允许超指数增长的窗口。

令 $u_j=(-1)^jp_j(s)$ 为式 (24) 的带符号消元坐标，负下标补零。写 $D u=(u_{j-2})_j$。直接由递推证明[精确变换](Passive/OvalFilter.lean)
$
v=H(1-\eta D)u,\qquad H_{00}=1,\quad
H_{jj}=(1+\eta^{2j})^{-1/2}\quad(j>0).
$
其中 $v_j=(-1)^jP_j(s)/\sqrt{1+\eta^{2j}}$ 对 $j>0$ 成立，$v_0=1$。常数项必须单独处理。有限窗口变换的奇异值属于 $[63/128,65/64]$。由[双向推送](Passive/OvalNormal.lean)，物理消元法向的相对宽度 $W$ 满足
$
\frac{63}{130}W_T\le W\le\frac{130}{63}W_T,\qquad
\lim_{k\to\infty} W(k,d+2)^{1/k}=e^{-V_\eta(I)} .
$
极限适用于最终 $d\ge2k$ 或 $k/(d+2)\to t\in(0,1/2]$，假定每项 $0<k<d+2$。[式 (28) 的导数积分](variation.md)和[式 (30) 的椭圆积分闭式](landen.md)已另证。此处的半质量界未确定精确平台起点。

## 式 (23) 的非负场景风险

[相机](Passive/OvalCamera.lean)取 $d+1$ 个物点、$d+2$ 个传感器坐标。左移先丢弃第一个物点，再在右端补两个零。直接相加得到
$
K_t x=\frac{Sx+\eta Lx+(1+\ell\eta)t E_0x}{1+\eta}.
$
这里 $S$ 右移，$E_0$ 只在右端补零，$L$ 是上述左移。保留了共同因子，因为误差球在传感器坐标给定。条件和[式 (23)](../normal-energy/satellite.md)一致，固定 $0\le\ell\le1$、$0\le\eta\le1/64$、$0\le a<b\le1/4$，每个物点非负，$x_0\ge1$，$\|x\|_2\le2$。$t$ 是谱比，下面将读出比例另记为 $\alpha$。

令 $s=(1+\ell\eta)t$。递推给出 $\langle u,K_tx\rangle=0$ 且 $|u_j|\le3^{-j}$。因而 $\|u\|^2\le9/8$，$\|u-e_0\|\le3/8$，$\langle u,E_0 x\rangle\ge1/4$。乘上斜率系数并将法向归一化后，响应至少 $1/16$。[正则性证明](Passive/OvalRegular.lean)还给出 $\|x\|/2\le\|K_tx\|\le2\|x\|$，由余维一得到有界右逆。推导中没有给每个物点添加固定正下界。

记 $R_\eta$ 为 $k$ 个固定实线性读出与任意解码器对谱比的最坏绝对误差下确界。噪声在读出前加入，二范数不超过 $\epsilon$。取 $\tau=(b-a)/8$，$I=(1+\ell\eta)[a,b]$，$S_*=\min\{b-a,W(k,d+2)+\epsilon\}$。由[尺度与区间变换](Passive/OvalRisk.lean)、[固定相机风险定理](Passive/Joint.lean)得到
$
\frac{\tau}{6}S_*\le R_\eta\le \frac{8}{\tau}S_*.
$
比例变化时仍在原始谱比上计误差。$\eta$ 已知，标定区间不确定的比较另见[定理 15](satellite.md)。

[风险极限](Passive/OvalReading.lean)对 $0<k<d+2$、$k\to\infty$ 给出
$
\frac{-\log R_\eta}{k}\longrightarrow
\begin{cases}
Q_\eta & \epsilon=0,\\
\min(Q_\eta,\gamma)&\epsilon>0,\quad -\log\epsilon/k\to\gamma\ge0 .
\end{cases}
$
当 $k/(d+2)\to\alpha\in(0,1)$ 时 $Q_\eta=F'(\alpha)/(2\alpha)$。在以上平台窗口内 $Q_\eta=V_\eta(I)$，覆盖比例趋零。$\alpha\to1$ 的式 (25) 由[另一组有限窗界](reversal.md)证明。

## 临界通量处的噪声阈值

取式 (29) 的临界 $\ell$，固定 $\eta>0$ 且 $12000\eta\le g$，$g$ 为[端点变化的二阶系数](Passive/OvalEndpoint.lean) secondChange。对同一平台窗口序列，记 $D=Q_0-Q_\eta$。[惩罚公式](Passive/OvalPenalty.lean)给出
$
\frac{\eta^2 g}{2}\le D\le \frac{18000}{b-a}\eta^2,\qquad
\lim\frac1k\log\frac{R_\eta}{R_0}=
\begin{cases}
D & \epsilon=0,\\
\min\{D,\max(0,\gamma-Q_\eta)\}& \epsilon>0 .
\end{cases}
$
第二行沿用上面的噪声指数条件。$\gamma\le Q_\eta$ 时指数差消失，这并不保证风险相等。$Q_\eta<\gamma<Q_0$ 时只能看到部分差异，$\gamma\ge Q_0$ 时保留完整指数差。只要右侧严格大于 $\delta$，充分长阵列就有 $R_\eta>e^{k\delta}R_0$。无噪情形可直接取 $\delta=\eta^2 g/4$。先固定副路强度再令读出数增长，此证书没有交换两个极限，也没有确认为系统 B 的实测效应。

## 独立检查

[复算脚本](verify_oval_plateau.py)用复距离、257 点全圆求积和 48 个正阶，检查 82 个正则势值、16 份混合补偿概率，并在 54 个边界点源组合上直接积分。在奇点两侧分别令角差为 $\pm\pi u^4$，用 expm1 计算近点差。将积分警告视为失败，最大边界差约 $2.68\times10^{-14}$。离散角频率检查不承担全阶证明。

另在 4 个 $\eta$ 值与 $t=1/4,1/2$ 上，将补偿概率分别保持原样或增加 $2(a\cos\theta+b\sin 2\theta)$。通过两角直接距离求积检查能量差是否等于 $(1-t)^2[(1+\eta)a^2+(1-\eta^2)b^2/2]$，16 组最大误差约 $8.95\times10^{-16}$。检查只针对正则项、交叉项和外部项，未把离散内点当作有限自能概率。

[裁剪矩阵复算](verify_oval_normal.py)从式 (23) 的矩阵左零向量出发，检查 120 组法向变换，最大二范数差约 $1.47\times10^{-15}$。另在 64 个余弦角中点上用奇异值平方检查 588 个同序号谱比较，含重根、极窄区间和无副路分支。检查使用绝对舍入容差，不以浮点数验证极限。

同一脚本在 135 组式 (23) 矩阵上逐一计算场景最小响应。对单位左零向量 $v$ 取 $w=K_t'{}^\top v$，定向使 $w_0>0$。最坏场景令 $x_0=1$，余下范数沿 $w$ 尾部的负部分分配。样本中的最小值约为 $0.54081918$。这个数只用于检查实现，定理使用统一下界。
