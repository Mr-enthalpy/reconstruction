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

## 椭圆边界上的实际构造

[Ellipse](Passive/Ellipse.lean) 取 $w=e^{2i\theta}$，$Y_\eta=w+\eta\bar w$，$\theta$ 服从与下节相同的概率律。用 $D_0=2,D_1=z,D_{j+2}=zD_{j+1}-\eta D_j$，则
$
D_j(Y_\eta)=w^j+\eta^j\bar w^j,\qquad
m_j=\int|D_j(Y_\eta)|^2=1+\eta^{2j}+2\mathbf1_{j=0}.
$
$D_j/\sqrt{m_j}$ 彼此正交且逐点模平方不超过 2，包括零阶。[OvalBasis](Passive/OvalBasis.lean) 证明相应的系数矩阵可逆，任意实正交旋转保持边界正交性，旋转后的逐点模平方不超过 $2n$。

[OvalGram](Passive/OvalGram.lean) 直接在这组归一化多项式上计算负区间的 Gram 算子。[OvalIntegral](Passive/OvalIntegral.lean) 取它的正交特征基旋转，得到上述同时对角关系、式 (8) 和混合积分的逐点比较。Lean 中的 `spectrum` 是边界正交坐标中的降序谱，区间与边界的两个二次型在此基下分别为 $\operatorname{diag}(L)$ 和单位阵。换回任意次数逐次递增的多项式基，两个矩阵同时合同，故 $\det(B+zG)/\det B$ 不变。[OvalPencil.generalized](Passive/OvalPencil.lean) 直接从积分的合同变换证明，对任意可逆复系数矩阵定义的多项式基，
$
\det B\ne0,\qquad \det(G-zB)=\det B\,\prod_{i<n}(L_i-z),\quad z\in\mathbb C.
$
同文件的 triangular 从严格上三角部分为零、对角非零推出可逆。

[OvalVolume](Passive/OvalVolume.lean) 用三角行列式证明
$
V(\varnothing)=n!\prod_{j=1}^{n-1}(1+\eta^{2j}) .
$
这里零阶的系数 $2$ 和范数 $2$ 抵消。$0\le\eta\le1$ 时分母介于 $n!$ 与 $2^n n!$ 之间。有限公式甚至允许 $\eta=1$ 的退化线段，域内 Green 核的解释不随之延伸。[独立精确检查](verify_oval.py) 从单项式 Laurent 常数项构造边界矩阵，比较矩阵束行列式与逐列积分，含 $\eta=0,1/8,31/32,1$，共 240 种分配。

## 椭圆受限能量与分位数

对固定 $0\le\eta<1$ 及 $0\le a<b\le1/4$，保持下节的负区间约定。记 $F_\eta$ 为两块角度概率律的截断能量下确界，区间质量为 $\alpha$，边界质量为 $1-\alpha$，与本文末尾的圆情形同一约定。$P$ 为最大距离平方乘积，$R=V(S)/V(\varnothing)$。[OvalPeak](Passive/OvalPeak.lean) 将上面的分母计算和逐点比较合并为
$
0\le\log P-\log R\le n(2\log 2+3\log n).
$

[OvalDomain](Passive/OvalDomain.lean) 证明 $T_\eta z=z+\eta\bar z$ 不会将距离缩至原来的 $1-\eta$ 倍以下。边界自能相对圆上同一角度律至多增加 $-\log(1-\eta)$。实区间点 $x$ 可写成 $T_\eta(x/(1+\eta))$，故跨块距离至少为 $(1-\eta)/2$。以此将圆上的一份有限能量见证转到椭圆，端点以未占质量那一块的有限能量见证补全。没有断言椭圆最优律就是圆上最优律的像。

[OvalCharges](Passive/OvalCharges.lean) 和 [OvalLaw](Passive/OvalLaw.lean) 用紧角区间上的极值、经验测度和两块独立抽样推出式 (6)、(7)。对 $n\to\infty$，$j/n\to\alpha\in[0,1]$，$0\le j\le n$，以及 $k/n\to t\in(0,1)$，
$
n^{-2}\sum_{i=0}^{j-1}\log L_i\to-F_\eta(\alpha),
\qquad -\frac{\log L_k}{2k}\to \frac{F_\eta'(t)}{2t}.
$
采用从零开始的下标。内点可微性由二次上接触和谱排序推出。取空部分积得到 $F_\eta(0)=0$，见 energy_zero。此处没有 $\eta$ 随 $n$ 逼近 1 的一致性结论，也没有从椭圆广义谱直接推出带副路相机的风险或精确通量临界点。

## 纯错位相机

[CircleLaw](Passive/CircleLaw.lean) 取 $(0,\pi]$ 上归一化 Lebesgue 概率。$Y(\theta)=e^{2i\theta}$，因此整数频差非零时指数函数积分为零。对任意实正交基，将其向量用作 $A$ 的行，圆上 Gram 矩阵即单位矩阵。

[ArcIntegral](Passive/ArcIntegral.lean) 取 $X(\theta)=-(a+b)/2-(b-a)\cos\theta/2$，使特征函数直接对应法向 $((-t)^i)_{i<n}$。取连续 Gram 算子的特征向量作行，区间上的对角元恰为降序特征值。负号来自法向约定。将两块同时反射保留距离，圆的均匀分布也保持不变。Lean 的 equation8 直接使用负区间，反射回正区间的释义在本文给出。

shift_integral_limit 将式 (8) 送入部分积、单项分位数和传感器风险证明，覆盖 $0<k/n\to\alpha<1$ 的内点情形。该定理仍输入实际混合积分比的对数极限和试验二次式的上接触条件。它没有将相机条件替代为假定的谱宽比较。圆周积分描述已采用的欧氏噪声度量，不增加任何物理读数。

## 由混合积分直接过渡到最大距离乘积

令 $P_{n,j}$ 为同一角参数空间上距离平方乘积的上确界，$R_{n,j}=V(S)/V(\varnothing)$，$|S|=j$。对于错位相机的任意 $a<b$、$n\ge2$ 及 $0\le j\le n$，有

$$
0<R_{n,j}\le P_{n,j}\le (n!)^2(2n)^n R_{n,j}.
$$

**证明。** [ArcBound](Passive/ArcBound.lean) 在圆上直接取单项式基得到 $V(\varnothing)=n!$。故第一处非严格不等式来自概率积分。严格正性由谱值为正及式 (8) 给出。另取上述同时正交基，记列值矩阵为 $M$。对每个构型，按排列展开并用 Cauchy 不等式得

$$
|\det M|^2\le n!\sum_\sigma\prod_i |M_{\sigma(i),i}|^2.
$$

区间上的单项满足 $|q_j|^2\le (2n-1)L_j$，圆上满足 $|q_j|^2\le n$。放宽到公共因子 $2n$ 后，右端成为 $n!(2n)^n$ 乘上原来的排列和。它等于 $n!(2n)^n|\det A|^2 V(S)$。左端也含 $|\det A|^2$，消去即得结论。见 [pair_bound](Passive/DetBound.lean)。

[Peak](Passive/Peak.lean) 的 log_peak 给出一致误差

$$
0\le \frac{\log P_{n,j}-\log R_{n,j}}{n^2}
\le\frac{\log 2+3\log n}{n}.
$$

[PeakLimit](Passive/PeakLimit.lean) 的 equation6_peak 已将任意合法块数序列上的最大乘积极限传到式 (6)，包括端点。shift_peak_limit 进一步给出内点风险。剩下的极限问题是固定两块点数的离散对数能量趋于受限连续能量。这里已无需对最优测度另作有界密度近似来证明混合积分的下界。

## 受限能量的形式化与量词

取紧度量空间 $K$ 和两条连续曲线 $x,y:K\to\mathbb C$。纯错位模型在能量最小化时用 $K=[0,2\pi]$ 和上面的 $X,Y$，使两条曲线共用同一周期。行列式积分仍用 $(0,\pi]$ 上的归一化概率。对两份概率 $\mu,\nu$，在 $x,x$、$x,y$、$y,y$ 三对曲线上分别按乘积测度积分核

$$
H_m(z,w)=-\log\max(e^{-m},|z-w|),\qquad m=0,1,\dots
$$

得到 $u_m,v_m,w_m$。记 $Q_t(u,v,w)=t^2u+2t(1-t)v+(1-t)^2w$。静态质量约束下的能量值定义为

$$
F(t)=\inf\{B\in\mathbb R:\exists\mu,\nu,\ \forall m,\ Q_t(u_m,v_m,w_m)\le B\}.
$$

调用取到极小值的定理时必须给出有限可行上界。这样即使实数库把 $\log 0$ 定义为零，对角线上的核值也严格为 $m$，不会把有原子的无穷自能记作零。在紧集上，核有共同有限下界，加常数后用单调收敛可读作通常的对数能量。与几何集合上的测度表述一致的理由如下。每份角度概率可推到曲线像上。反过来，负区间上的 $z$ 可取 $\theta=\arccos((-2z-a-b)/(b-a))$，圆上取辐角在 $[0,2\pi)$ 的代表再除以二。这两个可测右逆允许分别拉回两块概率，保留每级截断积分。两块不相交，固定质量的总测度因此与两块概率的加权和给出同样的极值。质量为零的块任选概率即可。这里的可测右逆、反射及单调收敛为纸面释义，Lean 直接使用角度概率和所有截断。

* [weak_compact](Passive/WeakCompact.lean) 在紧 Hausdorff 空间上取概率测度超滤子的连续函数积分极限，用 Riesz–Markov–Kakutani 表示得到总质量为 1 的测度，证明弱拓扑下的紧性。
* [simultaneous 与 attained](Passive/Constrained.lean) 利用积测度的连续性及紧集递降交，将每个截断各自可行变成同一对测度对全部截断可行，并证明最小值取到。
* [witness 与 contact](Passive/Contact.lean) 在内点利用三个正系数和各分量在第零级的下界推出三个单独的有限上界。令截断趋于无穷得到 $U,V,W$。固定这对测度，$Q_s(U,V,W)$ 对每个内点 $s$ 控制 $F(s)$ 且在 $t$ 相等。其一次项提供 $D$，二次余量可取 $|U-2V+W|$。这一步不要求极小者唯一。
* [uniform_floor](Passive/EnergyLimit.lean) 证明任意 $B<F(t)$ 都有一个固定截断，在 $t$ 的整个邻域同时对所有测度对给出严格大于 $B$ 的代价。这允许质量比例和点集同时变化，无需另设经验测度收敛的假设。

记 $s=j/n$，$f=-\log P_{n,j}/n^2$。[shift_energy](Passive/EnergyLimit.lean) 将以下三个输入接到内点风险和 $F$ 的可微性，免去积分比极限和二次接触假设。

1. 每个内点存在有限能量上界。
2. 每个 $m$ 可选测度对使 $Q_s(u_m,v_m,w_m)\le f+m/n$。经验测度计入 $n$ 个自配对，预期恰给出此修正。
3. 若某对测度满足所有 $u_m\le U,v_m\le V,w_m\le W$，则 $f\le Q_s(U,V,W)-(sU+(1-s)W)/n$。独立抽点时同一块的配对数分别为 $j(j-1)$ 和 $(n-j)(n-j-1)$。

以上三个输入在纯错位相机上均已证出。第二项由 uniform_floor 给出极限下界，第三项应用于极小者给出上界。Lean 中的 energy_limit 已证明该夹逼过程。

## 从离散点集到具体相机，消去三项输入

[Grid](Passive/Grid.lean) 对满足 $|z_i-z_j|\ge c|i-j|/N$ 的网格证明

$$
\frac1{N^2}\sum_{i,j}H_m(z_i,z_j)\le 2(1-\log c)+1,\qquad
0<c\le1,\quad m\le N .
$$

证明将每行的非对角代价放宽到 $\sum_{l=1}^N-\log(cl/N)$，再用 $d\mapsto d(1+\log N-\log c-\log d)$ 的相邻差求和。$d=0$ 单独处理。[FiniteArc](Passive/FiniteArc.lean) 取 $N=m+1$，$\cos\theta_i=7/8+i/(8N)$。区间上可取 $c=(b-a)/16$，圆周上借助实部 $2\cos^2\theta_i-1$ 可取 $c=1/8$，跨块距离至少 $1/2$。因此每个截断都有统一有限上界。simultaneous 给出一对对所有截断都有效的概率。

[Empirical](Passive/Empirical.lean) 对每块分别归一化有限个 Dirac 测度形成经验概率。空块任取概率，其权重为零。[CappedPairs](Passive/CappedPairs.lean) 将所有有序点对的截断和精确分成对角线 $nm$ 与两倍的上三角和。后者记为 $S_m$。则

$$
e^{-S_m}=\prod_{i<j}\max(e^{-m},|z_i-z_j|)^2 .
$$

在最大乘积构型上立刻得到第二项。反向在[乘积概率空间](Passive/Draw.lean)上，对角线外的每一对位置独立。于是 $S_m$ 的期望等于

$$
j(j-1)u_m+2j(n-j)v_m+(n-j)(n-j-1)w_m.
$$

[BlockDraw](Passive/BlockDraw.lean) 在每一级选择不超过期望的构型，以 $U,V,W$ 取代三个分量后有共同上界。紧集递降交保证存在同一构型对全部截断有效，取指数再令 $m\to\infty$ 即得第三项。这里允许抽到重合点，取极限时正的乘积下界自动排除重合。[ArcCharges](Passive/ArcCharges.lean) 证明全实轴参数化与紧周期区间给出相同最大值。

[ArcEnergy](Passive/ArcEnergy.lean) 的 equation6_arc 在 $0\le t\le 1$ 上完成式 (6)。端点处一块的质量为零，用另一对有限自能测度的相应分量补足这一块，跨块代价由固定间距控制。这样也覆盖块数趋于无穷而所占比例趋零的情形。

[ShiftLaw](Passive/ShiftLaw.lean) 的 equation7_arc、theorem12_interior、noiseless、noisy_log 给出纯错位相机的内点结论。设 $n$ 为像素数，$n-1$ 为物点数，$1\le k<n$，$k\to\infty$，$k/n\to t\in(0,1)$。Lean 中序列变量 $d$ 表示 $n-2$。对 $0\le a<b\le1/4$，$F$ 在 $t$ 可微，$Q=F'(t)/(2t)\ge0$。若像素噪声半径的 $k$ 次根趋于 $r$，则最优风险的 $k$ 次根趋于 $\min(1,\max(e^{-Q},r))$。无噪时极限为 $e^{-Q}$。正噪声满足 $-\log\epsilon/k\to\gamma\ge0$ 时，风险负对数除以 $k$ 趋于 $\min(Q,\gamma)$。这几个最终入口均不输入能量渐近、极小者、导数、谱宽比较或相机正则性。

另见[比例趋一](exterior.md)的独立端点证明。本证明尚未得到显式平台常数或一般椭圆广义谱。[独立有理数核对](verify_determinant.py) 在三个区间和 $1\le n\le5$ 的所有块位置选择上，直接展开距离平方的 Laurent 多项式，与 Gram 主子式逐项比较，共 186 组。仅为离线验证。
