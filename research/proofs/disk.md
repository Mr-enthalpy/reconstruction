# 同一传递函数像域可以有不同的有限比例风险指数

[定理 19](../normal-energy/domain.md) 在充分长的阵列上只需像域和谱比区间。这里否定把这一结论原样推广到任意固定比例。第一对例子连场景横截条件也满足。第二对例子覆盖任意预先给定的有界比例范围，但只用于分离法向宽度，且另有严格同像证明。

## 两个抽头保留了什么

沿用单次曝光、共同格距、强度线性叠加、平移不变与完整窗口。考虑两个非负有限核
$$
f_c(w)=w+c,\qquad g_c(w)=1+cw,\qquad 0\le c<1.
$$
两核通量相同。需要单位通量时同时除以 $1+c$，宽度与无噪同像不变，下文带噪公式使用上式的单位。它们属于条件模型，未对 Axon 20 作参数估计。

[DiskCamera](Passive/DiskCamera.lean) 证明 $F_c=f_c/g_c$ 在单位圆上双射，逆为 $F_{-c}$。[DiskLift](Passive/DiskLift.lean) 与 [DiskAngle](Passive/DiskAngle.lean) 证明
$$
F_c(e^{ix})=e^{i\beta_c(x)},\quad
\beta_c(x)=x-2\arctan\frac{c\sin x}{1+c\cos x},\qquad
\beta_c'(x)=\frac{1-c^2}{1+c^2+2c\cos x}.
$$
提升每周期增加 $2\pi$，任意割线斜率在 $(1-c)/(1+c)$ 与 $(1+c)/(1-c)$ 之间。分母实部严格为正，故有连续周期辐角，绕数零。两符号是一次多项式，在单位圆上 Lipschitz。这最后两个常规推论直接由表达式读出，未调用一般绕数库。所有 $c$ 的像域均为单位盘。

令 $S$ 为错位一格嵌入，$E$ 为直接嵌入，物体有 $d$ 格、观测有 $d+1$ 格。消元对应 $z=-t$。精确恒等式为
$$
K_c(-t)=(1+ct)(S+u_c(t)E),\qquad u_c(t)=\frac{c+t}{1+ct}.
$$
$K_c$ 的最小奇异值至少 $(1-c)(1-t)$，法向正比于 $(( -u_c(t))^j)_{j=0}^d$。这些结论在 Lean 中分别以显式算子等式、范数下界及正交等式验证。第一项为 1，列满秩，故法向只有一维。[DiskInterval](Passive/DiskInterval.lean) 证明像区间满射，单位法向宽度逐个有限窗口等于纯错位模型在 $[u_c(a),u_c(b)]$ 上的宽度。尽管
$$
\frac{u_c(b)-u_c(a)}{1-u_c(a)u_c(b)}=\frac{b-a}{1-ab},
$$
有限的幂次数仍能区分这两个区间。等式由通分即得。

## 风险指数在一整段有限比例上分离

若 $0\le a<b\le1/4$，$c\le1/4$ 且 $u_c(b)\le1/4$，[DiskRegular](Passive/DiskRegular.lean) 构造了单位法向、一致有界的右逆与横截下界。关键是原场景约束 $x\ge0,\ x_0\ge1,\ \|x\|_2\le2$ 下
$$
\langle v(u), (E+c S)x\rangle=(1-cu)\langle v(u),Ex\rangle\ge (15/16)(9/20)\ge2/5
$$
其中 $v$ 未归一化。于是 [DiskLaw.law](Passive/DiskLaw.lean) 对 $k\to\infty,\ k\le d,\ k/(d+1)\to\alpha$ 和 $\epsilon^{1/k}\to r$ 证明
$$
R_c^{1/k}\longrightarrow \min\{1,\max\{e^{-Q(u_c(a),u_c(b),\alpha)},r\}\}.
$$
$R_c$ 是固定已知状态、最优固定线性读数与任意解码器的最坏谱比误差。Lean 中 error 的长度参数为 $d-1$，与前文的 $d$ 相差 1。$Q$ 用 Long.Q 的读数比例约定。

取 $[a,b]=[0,1/8]$，$c=0$ 或 $1/10$。变换后的区间分别为 $[0,1/8]$ 和 $[1/10,2/9]$。当 $d=k$ 时两者的 $(2+a'+b')/(b'-a')$ 分别为 17 和 19。[distinct](Passive/DiskLaw.lean) 给出严格不同的无噪风险根极限
$$
(17+\sqrt{288})^{-1} > (19+\sqrt{360})^{-1}.
$$
[DiskContinuity](Passive/DiskContinuity.lean) 进一步证明 $Q$ 在 $[0,1]$ 上连续。对趋于某个正比例的序列 $\alpha_i$，逐个取 $k_i>i$ 及一个窗口，使实际比例和宽度根分别距离 $\alpha_i$ 和理论根值小于 $1/(i+1)$。这些选择来自固定比例极限。再对所选序列使用任意变比例极限，唯一性给出连续性。零点由已证的平台充分条件补齐。

故 [persists 与 pair_rates](Passive/DiskGap.lean) 证明存在 $\delta>0$，所有 $1-\delta<\alpha\le1$ 的无噪极限仍严格分离。可缩小 $\delta$ 使其小于 1，等价于 $1\le\lim d/k<1/(1-\delta)$。未给出最大邻域。

## 对任意有界比例范围的宽度反例

[DiskTaylor](Passive/DiskTaylor.lean) 在 $-1$ 处展开 $(-u)^j=((1-u)-1)^j$。按 $1-u$ 的幂只保留前 $k$ 项，所有像素共用 $k$ 个系数。$|1-u|\le1-c$，单坐标余项至多 $2^j(1-c)^k$。用 $d+1\le2^d$ 及法向长度至少一，得相对宽度 $W_c\le4^d(1-c)^k$。

[DiskSeparation](Passive/DiskSeparation.lean) 固定 $M\ge1$ 为整数及任意 $0<r<1$，先选
$$
c=1-\frac{r e^{-Q(a,b,1)}}{10\cdot4^M}.
$$
这对核与 $k,d$ 无关。纯错位由[端点定理](nodes.md)及前缀投影满足 $4W_0\ge e^{-kQ(a,b,1)}$。因而同时对所有 $1\le k\le d\le Mk$ 有
$$
W_c\le 4 r^k W_0 .
$$
这排除了仅由像域和区间决定、对所有核通用的有限比例门槛。没有排除每组核有自己的线性门槛，尤其不反驳[命题 24](../normal-energy/short-window.md)。一般 Lipschitz 代数尾核能否逐核取线性门槛仍未解决。

### 这里宽度不能转成场景风险

对 $9/10\le c<1$，$d\ge2$，在前两格写入
$$
x_s=\tfrac{10}9(c+s,\ 1+cs,\ 0,\ldots).
$$
每项非负，首格至少 1，两个非零项各至多 $7/5$，故欧氏范数小于 2。卷积交换给出 $K_c(-a)x_b=K_c(-b)x_a$。[DiskCollision.blind](Passive/DiskCollision.lean) 证明所有读数预算、所有非负噪声半径下 $R_c=(b-a)/2$。完整观测也只有常数估计的最坏保证。强混合例满足秩下界，却违反横截条件。

[独立有理数复算](verify_disk_window.py) 检查 252 列、252 个截断及 24 对严格同像，包括 $c=1-2^{-24}$。这里只用合成标量模型。卷积的因子交换歧义可参见 [Walk 等的工作](https://arxiv.org/abs/1701.04890)，相关算子逼近背景见[加权复合算子的逼近数](https://www.sciencedirect.com/science/article/pii/S002212361830034X)。文献对照不承担上述有限比例结论的证明，也不足以判定优先权。
