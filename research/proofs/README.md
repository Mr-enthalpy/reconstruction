# 标定分支的间隙怎样进入多光谱估计？

在[错位双带模型](../shared-readouts/width.md)中加入共享相对通量。设 $d\ge1$，$x_j\ge0$，$x_0\ge1$，$\|x\|_2\le2$，仅 $0\le j<d$ 可非零。相容标定给出非空集合 $B\subset(0,\infty)$，真实谱比为 $t\in[l,h]$，$0\le l\le h$。只在已知相对通量 $b\in B$ 时才可直接把有效谱比 $u=bt$ 译回入射谱比。假设所有 $bh\le1/4$。一次固定被动曝光的读数为
$$
y_i=x_{i-1}+bt x_i+e_i,\quad 0\le i\le d,\qquad \|e\|_2\le\epsilon .
$$
$b$ 是相对增益。举例中 $b=3$ 可由两带绝对通量分别为 1 和 $1/3$ 再统一归一化实现。每个相容状态都允许全部亮度和谱比。没有采用新观测、训练样本或系统 B 的实测核。此处的相对增益不等于[副路强度](../normal-energy/satellite.md) $\eta$。

## 定理 21　只检验标定状态对即可

令 $R$ 为观测整幅图时允许任意解码器的最小最坏绝对误差。对 $\delta\ge0$ 定义
$$
W(\delta)=\sup_{\substack{b,c\in B,\ b\le c\\cl-bh\le\delta}}
\min\left(h-l,\frac{(c-b)h+\delta}{c}\right).
$$
则
$$
\frac{W(2\epsilon)}2\ \le R\le\ \frac{W(8\epsilon)}2.
$$
特别地无噪时 **精确等于 $W(0)/2$**。集合无需连通、紧致或有限。端点都纳入区间，跨分支的一对在 $cl-bh=\delta$ 时已经贡献整个 $h-l$。公式不要求上确界由某个状态对取到。

**证法与 Lean 对应。** [Core](Passive/Core.lean) 中 Can 表示存在一个解码器在每个合法观测上都达到半径 $r$，Close 是双边差分界。对于每个观测，所有相容目标的两两距离不超过 $2r$ 当且仅当 Can 成立。必要性用同一估计值，充分性取该集合上确界减 $r$，空集任取。由此也可令 $r$ 取所有同像对距离上确界的一半。[实数实例](Passive/Window.lean)由 Mathlib 的条件完备性消去抽象域假设。程序以“对每个候选半径判定是否可达”表达结论，不需要构造最坏点。

下界用单物点 $x=(1,0,\ldots)$。若 $|bt-cs|\le2\epsilon$，两幅图的中点能由两边分别加合法噪声得到。上界反过来从任意同像对推出 $|u-v|\le8\epsilon$。具体地令 $g=|u-v|$，从 $x_d=x'_d=0$ 向前递推，得 $|x_j-x'_j|\le(8/3)(g+\epsilon)$。第零行及 $x_0\ge1$ 给 $g\le2\epsilon+(2/3)(g+\epsilon)$。这些步骤均在 Core 中证明，包含从欧氏能量得到逐点界。

最后求所有满足 $|bt-cs|\le\delta$ 的目标差上界。[Gaps](Passive/Gaps.lean) 证明其恰为 $W(\delta)$。当 $b\le c$ 且 $t\ge s$，可行性给 $cl-bh\le\delta$，同时 $c(t-s)\le(c-b)h+\delta$。若 $b>c$，该方向的差由同增益 $(c,c)$ 的项覆盖。反向对每个入选对取 $t=h$，$s=\max(l,(bh-\delta)/c)$ 即达到对应项。形式定理 test_iff 不含除法，直接检查上面最小值两项至少一项不超过给定界。RealWindow.exact 和 RealWindow.noisy 把这一判据接回场景和解码器。

**严格反例。** 取 $0<a\le1/24$，$[l,h]=[a,2a]$。相同的极端标定状态 1 和 3，留下的结果取决于中间分支。

| 相容集 | 结果 |
|---|---|
| $\{1,3\}$ | 若 $8\epsilon<a$ 则 $R\le4\epsilon$，特别 $R(0)=0$。若 $2\epsilon\ge a$ 则 $R=a/2$ |
| $\{1,2,3\}$ | 一切 $\epsilon\ge0$ 都有 $R=a/2$ |

证明见 isolated、touching_limit、gap_closed。未求出第一行两阈值间的精确转变。此例反驳把原始参数直径普遍当作场景风险的做法。[定理 17](../normal-energy/coherent.md)使用小邻域、有独立响应方向的三坐标，不能据此反驳它。此处只有乘积 $bt$ 进入观测，跨越空隙的可行性必须另算。

## 定理 22　固定读数如何利用间隙

[Rows](Passive/Rows.lean) 用有限递推实现 $p_z y=\sum_{j=0}^d(-z)^j y_j$，证明线性、无噪消元式 $p_z y=(u-z)\sum_{j<d}(-z)^j x_j$，以及对 $0\le z\le1/4$，右边亮度因子在 $[1/3,8/3]$ 内。噪声项不超过 $4\epsilon/3$。这些估计直接包括最后一行与 $d=1$。

设 $L$ 是同一帧的固定读出。若在每个像素绝对值不超过 $M$ 时可由 $L$ 估计 $p_z y$ 到 $M\rho_z$ 之内，且 $L y=L y'$，取 $u\ge v$，则
$$
u-v\le 8\epsilon +6(3+\epsilon)\rho_z
       +7\left[(z-u)_++(v-z)_+\right].
$$
两幅图逐点模至多 $3+\epsilon$。将亮度因子乘 3 后拆成 1 与 $[0,7]$ 的余量，只有落在 $[v,u]$ 外才可能反向贡献。于是对于所有 $|t-s|>2r$ 的候选对，若分别存在一个 $z\in[v,u]$ 使 $u-v>8\epsilon+6(3+\epsilon)\rho_z$，则存在误差至多 $r$ 的解码器。这里按有效谱比排序，入射谱比可能恰好反序。[Fibers](Passive/Fibers.lean) 的 from_defects 证明这个充分条件，Rows.projected 允许 $z$ 在区间外。Core.compressed_iff 给精确的同读数判据。

当 $L$ 直接存储若干行时，对所存节点 $\rho_z=0$。例如在 $\{1,3\}$ 的例子中，只需一行 $z=5a/2$，当 $8\epsilon<a$ 即可隔开两分支。分支内部的连续谱比精度仍要另外保证。若使用任意权重，$\rho_z$ 可取 $p_z$ 到行空间的一范数距离，由逐项绝对值不等式得到。这个范数解释和本段实例为纸面推论，形式化入口接收 Defect 或确切的所存行。结论仅是充分性，没有把统一逼近误差当成所有情形的必要条件。

## 副路状态与相对增益的区别

[定理 15 的新证明与 Lean 覆盖范围](satellite.md)给出另一类标定不确定性。副路同时改变两个空间位移的权重，具有与相对增益模型不同的同像机制。名义状态传递适用于任意固定映射。对固定线性读出，另用一次反向递推将带噪同读数对改造成无噪同读数对，得到不依赖读出行数、阵列长度和谱比区间的常数。

[定理 27 的共同法向与局部联合风险](common.md)将任意固定读数和标定相容集放入同一个宽度，并给出全局下界失效的严格反例。

[定理 29–30](shapes.md) 检验独立曝光下的实交叉系数，给出未知感光测度导致的严格有限窗歧义并求出同形状标定后的无噪风险。行列式、重拟合误差及风险判据已形式化。非唯一性构造有纸面证明和有理数脚本。

[定理 38](quotient.md) 用商空间中的零强度响应曲线给出任意线性读数的误差量级。[定理 39、40](edge.md) 对包含谱比零端点的任意坐标集给出完整判据，对偶间距布局给出端点附近的误差指数。[all_masks](Passive/AllMasks.lean) 已证明允许零谱比的有限混合坐标判据。商空间误差阶、最先可见幂次及端点先验的变化为纸面证明。

[定理 37](masks.md) 分类临界窗全部最小坐标集。[Mask](Passive/Mask.lean) 已证最紧凑方案的精确判别，[AntiDiagonal](Passive/AntiDiagonal.lean) 已证两个系数的分解，[AtomSecant](Passive/AtomSecant.lean) 从零点处右逆导出阵列上的有限差分精确碰撞方程。[blind](Passive/Blind.lean) 已在全正候选下消去右逆、满秩、节点存在等输入，由缺失任一必取项推出两个合法有限混合的严格碰撞。[SharpMask](Passive/SharpMask.lean) 已证有限混合的最少补充项数、等号布局与可达性。一般线性读出维数下界及误差阶为纸面证明。

[定理 33](split.md) 与[定理 34–35](spread.md) 从共同的法向递推分离标定二阶矩中的未知间距项，刻画有限强度候选集的可检验性。[SeparationMoment](Passive/SeparationMoment.lean) 至 [Consistency](Passive/Consistency.lean) 已证单一强度分解、稳定性上界和有限混合对单点的两级偏离证书。[多候选及定理 36](near-zero.md) 另证有限混合的递推、临界窗精确判别、两种线性界、候选间距常数及近零质量换算。一般微分和隐函数定理应用为纸面证明。

[定理 31](tails.md) 给出同形状副路强度歧义 $\log\Delta_n=-4n\log n+O_h(n)$。共用未知感光测度，要求标定形状单位已知。[Tails](Passive/Tails.lean) 已证两链消元、噪声传播和带符号条件的二行解码。极点估计、渐近上下界和单带延拓为纸面证明。

## 复算与证明边界

在本目录使用 Lean 4.24.0 和锁定的 Mathlib v4.24.0。标准安装可运行以下命令。若工具链只有解释器而缺少 C 头文件，可在依赖源码准备好后用 lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Data.Real.Archimedean Mathlib.Tactic.Positivity Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.LinearAlgebra.FiniteDimensional.Basic Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Real.Sqrt Mathlib.Topology.MetricSpace.Contracting Mathlib.Analysis.Normed.Module.Basic Mathlib.Analysis.Normed.Group.Constructions Mathlib.Tactic.Abel Mathlib.Tactic.FieldSimp Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Prod Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Analysis.InnerProductSpace.Spectrum Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.MeasureTheory.Function.L2Space Mathlib.Topology.Instances.Matrix Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Polynomial.Roots Mathlib.LinearAlgebra.Basis.VectorSpace Mathlib.MeasureTheory.Integral.Pi Mathlib.LinearAlgebra.Vandermonde Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.MeasureTheory.Measure.FiniteMeasureProd Mathlib.Probability.Independence.Basic 取得本节依赖。

~~~powershell
lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Tactic.Positivity Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.LinearAlgebra.FiniteDimensional.Basic Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Real.Sqrt Mathlib.Topology.MetricSpace.Contracting Mathlib.Analysis.Normed.Module.Basic Mathlib.Analysis.Normed.Group.Constructions Mathlib.Tactic.Abel Mathlib.Tactic.FieldSimp Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Prod Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Analysis.InnerProductSpace.Spectrum Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.MeasureTheory.Function.L2Space Mathlib.Topology.Instances.Matrix Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Polynomial.Roots Mathlib.LinearAlgebra.Basis.VectorSpace Mathlib.MeasureTheory.Integral.Pi Mathlib.LinearAlgebra.Vandermonde Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.MeasureTheory.Measure.FiniteMeasureProd Mathlib.Probability.Independence.Basic
lake build
& ../../.venv/Scripts/python.exe -B verify_determinant.py
& ../../.venv/Scripts/python.exe -B verify_oval.py
& ../../.venv/Scripts/python.exe -B verify_nodes.py
& ../../.venv/Scripts/python.exe -B verify_gaps.py
& ../../.venv/Scripts/python.exe -B verify_repair.py
& ../../.venv/Scripts/python.exe -B verify_leak.py
& ../../.venv/Scripts/python.exe -B verify_cutoff.py
& ../../.venv/Scripts/python.exe -B verify_ray.py
& ../../.venv/Scripts/python.exe -B verify_ray_nodes.py
& ../../.venv/Scripts/python.exe -B verify_exchange.py
& ../../.venv/Scripts/python.exe -B verify_common.py
& ../../.venv/Scripts/python.exe -B verify_shapes.py
& ../../.venv/Scripts/python.exe -B verify_tails.py
& ../../.venv/Scripts/python.exe -B verify_moment_split.py
& ../../.venv/Scripts/python.exe -B verify_spread.py
& ../../.venv/Scripts/python.exe -B verify_jets.py
& ../../.venv/Scripts/python.exe -B verify_masks.py
& ../../.venv/Scripts/python.exe -B verify_edge.py
& ../../.venv/Scripts/python.exe -B verify_sweep.py
& ../../.venv/Scripts/python.exe -B verify_sweep_contact.py
& ../../.venv/Scripts/python.exe -B verify_oval_kernel.py
& ../../.venv/Scripts/python.exe -B verify_oval_flux.py
& ../../.venv/Scripts/python.exe -B -W error verify_oval_plateau.py
& ../../.venv/Scripts/python.exe -B verify_oval_normal.py
& ../../.venv/Scripts/python.exe -B verify_oval_edge.py
& ../../.venv/Scripts/python.exe -B verify_oval_joint.py
& ../../.venv/Scripts/python.exe -B verify_variation.py
& ../../.venv/Scripts/python.exe -B verify_landen.py
& ../../.venv/Scripts/python.exe -B verify_interval.py
& ../../.venv/Scripts/python.exe -B verify_monic.py
& ../../.venv/Scripts/python.exe -B verify_moments.py
& ../../.venv/Scripts/python.exe -B verify_rim.py
& ../../.venv/Scripts/python.exe -B ../normal-energy/response_numeric.py
& ../../.venv/Scripts/python.exe -B ../normal-energy/split_numeric.py
~~~

[有理数复算](verify_gaps.py)独立枚举对角带与方形的相交顶点，1217 组与端点公式精确一致，包括空隙两侧、相切、零宽区间及零谱比。另核对 60 组严格有理数的欧氏伴随、消元式和亮度界。有限枚举不承担一般证明。

## 原编号与机器证明

| 原文 | Lean 覆盖 |
|---|---|
| [12、13](../normal-energy/README.md) | [纯错位相机的连续证明](determinant.md) 已从 Gram 积分、混合行列式、紧性和截断能量推到部分积极限。[式 (6)](Passive/ArcEnergy.lean) 含两端点。[式 (7) 与定理 12](Passive/ShiftLaw.lean) 已证内点的导数、分位数、无噪与带噪风险极限，无独立能量输入。[命题 32](quantile.md) 的三点误差和部分平滑估计已证。[比例趋一的证明](exterior.md) 已证对应单项谱值和带噪风险。[统一极限](Passive/LongLimit.lean) 已含比例趋零的任意长窗，[平台](Passive/Platform.lean) 已证单调性及充分条件。[椭圆式 (8)](Passive/OvalIntegral.lean) 和[分母闭式](Passive/OvalVolume.lean) 已证。[广义谱的矩阵束恒等式](Passive/OvalPencil.lean) 与[椭圆式 (6)、(7)](Passive/OvalLaw.lean) 已证，使用固定参数及截断能量。[闭区间指数连续性](Passive/DiskContinuity.lean) 已证。[三次变形与折叠](landen.md#平衡测度的-poisson-峰值)已证明所有圆盘极小者的 Poisson 峰高闭式。[精确平台起点与双侧证书](onset.md)已证，含等号和两个端点。[平台前严格单调](strict.md)已证。[左侧二次渐近与三阶矩](quadratic.md)已证。命题 32 的有限常数尚未全部覆盖 |
| [14、15](../normal-energy/satellite.md) | 14 的临界值和二阶系数符号见 [Threshold](Passive/Threshold.lean)，[椭圆正则核](ellipse.md)已证重根界、精确递推和三阶一致余项，椭圆谱极限已扩展至缩放后的区间。[区间能量变形](Passive/OvalTrial.lean) 已证统一三阶误差。[能量翻号](Passive/OvalSign.lean)已证阈值两侧的线性方向，[双边估计](Passive/OvalOrder.lean)已证等号处下降量恰为二次阶。[有限强度翻号点](Passive/OvalDrift.lean)已证唯一性和一阶偏移及显式余项。[统一余项](Passive/OvalPivot.lean)与[翻号点消失边界](Passive/OvalBoundary.lean)覆盖随强度缩小的区间。[式 (26) 正密度、角矩和区间内扫掠势](plateau.md)已证。[边界等势](Passive/OvalSweep.lean)、[受限能量平台](Passive/OvalPlateau.lean)和[广义谱翻号](Passive/OvalSpectral.lean)已证至半质量端点。[单项谱增量](Passive/OvalInterlace.lean)、[任意长窗](Passive/OvalLong.lean)及[式 (24) 法向宽度极限](Passive/OvalNormal.lean)已证，含零比例。[式 (23) 条件相机](Passive/OvalCamera.lean)、[有限风险](Passive/OvalRisk.lean)、[内点与平台风险极限](Passive/OvalReading.lean)、[临界通量噪声阈值](Passive/OvalPenalty.lean)已证。[式 (25) 与风险反转](reversal.md)、[读出比例交点](Passive/OvalCrossing.lean)及[全窗口一致噪声公式](Passive/OvalAllWindows.lean)已证。[圆盘能量的双曲中点不等式与 (28) 的定量导数](variation.md)已证，含 (29) 的积分比值、[临界二阶系数](Passive/OvalQuadratic.lean)和[噪声遮蔽极限](Passive/OvalNoise28.lean)。[圆盘能量的折叠递推](landen.md)与[式 (30) 的椭圆积分闭式](Passive/LandenClosed.lean)已证，带显式三阶界。15 的完整 (31) 见 [equation31](Passive/Risk.lean)，含固定矩阵、任意解码和下确界。[三物点同像与全相容集定理](joint-window.md)把直径界和一致指数推广到任意非空副路相容集，要求至少三个物点。[全图充要条件](Passive/OvalDimension.lean)和[同直径反例](Passive/OvalExample.lean)给出两与三物点的差别 |
| [16](../normal-energy/readout.md) | [单节点交换](../normal-energy/exchange.md)的线性相关与宽度证书比较已证，[双边证书](nodes.md) 已从真实插值多项式、Parseval 和截断势差构造。[中分位网格估计](Passive/NodeRate.lean) 已由圆盘计数、尾积分和间距给出显式多项式损失。[概率律版](Passive/NodeLaw.lean) 已从分布函数广义逆、实际圆盘与对数积分构造两套节点。[势差识别](Passive/NodeIdentity.lean) 已由固定比例放大和定理 12 推出精确指数。[端点精确解](Passive/NodeEdge.lean) 与[式 (8)](Passive/NodeUnit.lean) 已证。[式 (33)](Passive/NodeEquation33.lean) 已从扫掠与接触方程证明一致小球界和统一次数。[几乎处处版本](Passive/NodeContact.lean) 已证势的连续性及左支撑点接触。[两次扫掠](sweep.md)已证转移密度、联合连续不动点、圆弧选择唯一性及双向稳定界。[测度存在性](Passive/SweepMatch.lean)和[反射弧支撑](Passive/SweepSupport.lean)已证。[区间对数势接触](Passive/SweepContact.lean)已证，含端点。[单点弧内外势](Passive/SweepArcPotential.lean)已证上界与弧内接触。[圆周总势](Passive/SweepClosed.lean)及[统一式 (33)](Passive/Theorem16.lean) 已证，对所有 $1\le k\le d\le Lk$ 无额外平衡假设。使用固定比例放大识别指数。未给出浮点读数精度保证 |
| [17、18](../normal-energy/coherent.md) | [17 的相干分离](coherent.md)已证 (38)、两坐标误差、两项见证选择和给定算子界下的严格同像，[欧氏场景及固定状态宽度](common.md)已证，[式 (39) 有限维版](Passive/Equation39.lean)已将相干坐标、六项响应检验与联合风险接通。[命题 28](../normal-energy/moment.md)中的代数分解、有限加权误差与奇分量逆已证。[shift_risk](Passive/ShiftRisk.lean) 已从错位一格模型和扰动界推出 (39)，含实际法向构造、极限配对与端点处理。[18 的有限窗定理与加强](leak.md)已证原像素法向唯一性、平方和估计、双向宽度和非负核降秩临界值。[已知状态风险](Passive/PixelRisk.lean)已证。[定理 17 连续像素证明](integral.md)已从 sinc 场接入 (36)–(39)。[18 的指数传递](Passive/PixelLimit.lean) 已证。[点采样、像素宽度与风险的统一极限](Passive/PixelProfile.lean)覆盖闭区间两端。[命题 28 的二阶余项](moments.md)已证至绝对和、任意矩形截窗和含噪奇分量反演 |
| [19、推论 20](../normal-energy/domain.md) | [新长度界 23、24](../normal-energy/short-window.md)的局部恒等式及两处误差吸收见 [Cutoff](Passive/Cutoff.lean)。[命题 26](../normal-energy/phase.md) 的相干级数、端点闭式与翻号实例见 [Phase](Passive/Phase.lean)。[固定比例反例](disk.md) 已证同域下非负场景风险指数可不同，也已排除只依赖像域的统一线性门槛。[推论 20 式 (51)](phase.md) 已从积分证明到域内距离的一致余项，含全区间符号。输入包括与边界相容的保形坐标。[定理 19 的有限下界](ray.md)已从矩阵束的内外解界直接证明至实欧氏宽度。[全区间节点与窗口定理](fold-nodes.md)已从内外解界推出全纯延拓及式 (43) 指数下的有限双边界。[Toeplitz 有限截面](toeplitz.md)已从符号控制证明内外解界及充分窗长。由一般星形域构造统一预算和内缩坐标仍待证 |

[定理 41](interval.md) 的两个固定比例、单比例与任意有限非端点集合的反例、两种逆界、保持平台起点且指数无界的嵌套区间均已形式化。入口 [DiskStable](Passive/DiskStable.lean) 汇集定理及反例。输入为条件风险指数，未证明从有限观测提取指数的精度。

所有计算仅用标量模拟，未作光学验收。
