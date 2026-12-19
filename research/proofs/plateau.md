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

此处没有在 $t=0$ 直接除以 $t$。比例趋零的单项广义谱极限、精确平台起点、式 (28) 的导数积分及 (30) 的椭圆积分闭式仍需独立证明。谱指数和实际相机的重建风险之间还需要算子与场景层的证明。

## 独立检查

[复算脚本](verify_oval_plateau.py)用复距离、257 点全圆求积和 48 个正阶，检查 82 个正则势值、16 份混合补偿概率，并在 54 个边界点源组合上直接积分。在奇点两侧分别令角差为 $\pm\pi u^4$，用 expm1 计算近点差。将积分警告视为失败，最大边界差约 $2.68\times10^{-14}$。离散角频率检查不承担全阶证明。

另在 4 个 $\eta$ 值与 $t=1/4,1/2$ 上，将补偿概率分别保持原样或增加 $2(a\cos\theta+b\sin 2\theta)$。通过两角直接距离求积检查能量差是否等于 $(1-t)^2[(1+\eta)a^2+(1-\eta^2)b^2/2]$，16 组最大误差约 $8.95\times10^{-16}$。检查只针对正则项、交叉项和外部项，未把离散内点当作有限自能概率。
