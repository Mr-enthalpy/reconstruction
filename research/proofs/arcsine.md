# 式 (4) 与具体错位相机的谱宽比较

[定理 12–13](../normal-energy/README.md)的读数空间以实际像素上的欧氏范数计量。本篇使用**连续**角度积分，没有用有限节点替换标定分布。这里的反正弦概率是比较一致误差与二次误差的数学工具，不是给物点或谱比指定抽样先验。

设 $a<b$，$t(\theta)=(a+b)/2+(b-a)\cos\theta/2$。记
$$
\langle f\rangle=\frac1\pi\int_0^\pi f(\theta)\,d\theta,\qquad
Gv=\langle (P(t(\theta))^\top v)P(t(\theta))\rangle .
$$
$P$ 有 $n$ 个实坐标。只要求 $P(t(\theta))$ 连续，且每个标量投影属于 $1,\cos\theta,\ldots,\cos((n-1)\theta)$ 的线性包。取 $0\le k<n$，以 $\lambda_{k+1}$ 表示 $G$ 降序的第 $k+1$ 个特征值。若 $0<l\le s(t)\le u$，定义
$$
w_k(s)=\inf\{r\ge0:\exists A:\mathbb R^k\to\mathbb R^n\text{ 线性},
\ \forall t\in[a,b]\ \exists z,\ \|P(t)-Az\|\le r s(t)\}.
$$
[Arcsine](Passive/Arcsine.lean) 的 scaled 与 equation4 证明
$$
\frac{\sqrt{\lambda_{k+1}}}{u}\le w_k(s)\le
\frac{\sqrt{2n-1}\sqrt{\lambda_{k+1}}}{l}.
$$
$s=1$ 给出原式 (4) 并稍微缩小上界。$s=\|P\|$ 恰好是代码中 Leak.width 的相对误差，见 [GramWidth](Passive/GramWidth.lean)。只有在 $s$ 有正下界时才从前者转到后者。

## 取等在哪里发生

[Cosine](Passive/Cosine.lean) 给出均匀角积分下的余弦正交关系。[Evaluation](Passive/Evaluation.lean) 构造
$$
K_x(\theta)=1+2\sum_{j=1}^{n-1}\cos(jx)\cos(j\theta).
$$
对上述次数的 $f$，$\langle K_x f\rangle=f(x)$，且 $\langle K_x^2\rangle=K_x(x)\le2n-1$。故 $f(x)^2\le(2n-1)\langle f^2\rangle$。$x=0,f=K_0$ 时等号成立。此例仅证明统一点值常数最优，未证明宽度上界取等。

[Principal](Passive/Principal.lean) 不假设所选读数彼此正交或满秩。任意 $A$ 对前 $k+1$ 个特征向量所张空间的转置作用有非零核，取其中的 $v$。若达到误差 $r$，则每个 $|P^\top v|\le ru\|v\|$，平方平均给出下界。上界取前 $k$ 个特征向量作为 $A$ 的列。正交补上 $v^\top Gv\le\lambda_{k+1}\|v\|^2$，调用点值界和[残差对偶式](Passive/Euclid.lean)即可。重特征值和零特征值都允许。

## 被动递推与有限实验风险

[TopMode](Passive/TopMode.lean) 与 [ArcRay](Passive/ArcRay.lean) 以带符号的 $P_0=1,\ P_1=-t,\ P_{j+1}=-tP_j-\eta P_{j-1}$ 实现实例，严格证明
$$
\langle P_j(t(\theta))\cos(j\theta)\rangle=\left(-\frac{b-a}{4}\right)^j .
$$
低次分量在这一频率为零。取任意非零投影中最后一个非零系数，立即得到非零角投影，从而 $G$ 正定。这个结论对任意实递推系数成立。被动光学解释仍需满足[副路模型](../normal-energy/satellite.md)的强度预算与通量约定。普通谱和边界度量对应的广义谱应分开使用。

取 $\eta=0$，$0\le a<b\le1/4$，$n\ge2$ 个接收像素，$n-1$ 个非负物点，$x_0\ge1,\ \|x\|_2\le2$。记 $L=\sqrt{\lambda_{k+1}}$，$H=b-a$。在原文噪声先于压缩、任意固定线性读数、任意解码器的约定下，[ArcShift](Passive/ArcShift.lean) 的 finite_risk 从相机本身推出
$$
\frac{H}{48}\min(H,L/2+\epsilon)
\ \le R_{k,n-1}(\epsilon)\le\
\frac{64}H\min(H,\sqrt{2n-1}L+\epsilon).
$$
Lean 中局部变量 $d$ 满足 $n=d+2$。先从 [Shift](Passive/Shift.lean) 构造统一正则条件，再用相机右逆证明单位法向和 $((-t)^j)_j$ 共线。两者相对宽度相同，原法向长度介于 1 和 2，最后调用 [Joint.fixed](Passive/Joint.lean)。常数没有优化。

[ArcLimit](Passive/ArcLimit.lean) 的 shift_limit 将这一比较接入[内点根极限](quantile.md)，消去原先需从外部给定的正谱、降序、相机正则性和 (4) 型上下界。仍需 (8) 的系数积分恒等式、积分比渐近和二次试验能量界。端点另需论证。未使用实测数据，不推断手机满足该条件模型。
