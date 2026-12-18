# 定理 17 的连续像素证明

[IntegralRisk](Passive/IntegralRisk.lean) 将[相干模型 (36)](../normal-energy/coherent.md) 接入 [式 (39) 的风险证明](coherent.md)。入口有两个。physical_column 验证每个物点的列等于含交叉项的强度积分。integral_risk 证明同一台相机的联合风险界。二者共用 camera、相容集、感光权重和同一小量条件。Lean 从给定的矩形瞳 sinc 场开始。Fraunhofer 场的物理推导、像素与衍射尺度匹配、无额外通道等均是模型输入，未由此识别系统 B。

## 命题与量词

设 $0\le a<b\le1/4$，记 $w=b-a$。取任意 Borel 概率测度 $\mu$，满足 $|u|\le h$ 几乎处处。令 $s=\int u\,d\mu,\ r=\int u^2\,d\mu$。允许非对称权重、点采样和混合测度。$\mu$ 在状态间固定。令 $0\le\ell\le1$，非空状态集 $\Theta$ 上任意指定 $\eta_\theta,q_\theta$，满足 $q_\theta^2\le\eta_\theta\le h$。设 $D_{\mathcal C}$ 为原文三个坐标差最大值的上确界。这里不要求直径由某一对状态达到。

定义只依赖区间的常数
$$
\tau=w/1024,\quad M=1/\tau+16(1+32/\tau),\quad
R=\min(w/4,1/(128M)),\quad
h_*=\min(w/600000000,R/(6144M)).
$$
constants 证明它们严格为正。若 $h\le h_*$，则对任意输入长度 $d\ge2$，存在一族实际单位法向 $N_\theta(t)$，使每个名义状态、每个固定线性读数预算 $k$ 和任意压缩前欧氏噪声上界 $\epsilon\ge0$ 同时满足
$$
\frac{\tau w}{98308}S \le R^{\rm joint}_{k,d}\le \frac{512}{\tau}S,\qquad
S=\min(1,w_k(N_\theta)+\epsilon+D_{\mathcal C}).
$$
场景按原文约束为首项至少 1、非负且二范数至多 2，解码任意。Lean 的维数参数写作 $d-2$，保证至少两个输入位置。$h$ 是支撑半径与副路强度的共同上界，可以取二者的最大值。对均匀矩形像素，代入 $s$ 和 $r=s^2+p^2/3$ 即为原式。这个矩形特例的矩计算没有单独形式化。以上阈值极保守，例如 $w=1/4$ 时仅约 $2.9\times10^{-19}$。其用途是给出维数无关的存在性证明。先前的数值例使用了更直接的矩阵检验，不能代入此阈值。

## 不经泰勒截断的证明

写 $f_j(u)=\operatorname{sinc}(j+u)$，$I_j=f_j^2$。周期性给出 $(j+u)f_j=(-1)^j u f_0$，包括中心。相差两级时右端相同。将等式乘 $f_{m-1}+f_{m+1}$ 并展开，
$$
2f_{m-1}f_{m+1}=(m-1+u)I_{m-1}-(m+1+u)I_{m+1}.
$$
因此令 $F_j=\int(j+u-s)I_j\,d\mu$ 就有 $2C_m-s(H_{m-1}-H_{m+1})=F_{m-1}-F_{m+1}$，其中 $H_j=\int I_j\,d\mu$。这是一条精确差分式。在同一奇偶类连续求和时，仅两端留下贡献。它适用于这里的矩形瞳和这两个移位，不能从屏幕显示层的格点几何直接推出。

令 $b_j=1/j$，约定 $b_0=0$，$\omega_j=1/j^2$ 且 $\omega_0=1$。极限核恰为 $D_m=b_{m-1}-b_{m+1}$。对 $j\ne0$，
$$
(j+u-s)I_j-u^2 I_0 b_j=-(u+s+u^2/j)I_j.
$$
这一步抽出 $u^2 I_0$ 的共同因子，避免直接对 $1/j$ 求绝对和。由 $I_j\le4u^2/j^2$ 和 $|I_0-1|\le8u^2$ 得到
$$
\begin{aligned}
|I_j-\mathbf1_{j=0}|&\le8\omega_j u^2,\\
|(j+u-s)I_j-(u-s)\mathbf1_{j=0}-u^2 I_0 b_j|&\le16h\,\omega_j u^2.
\end{aligned}
$$
取差后再用 $|D_m|\le\omega_{m-1}+\omega_{m+1}$，以及 $8u^2\le2h$。一次项积分为零，于是
$$
|H_j-\mathbf1_{j=0}|\le8r\,\omega_j,\quad
|T_m-D_m|\le18h(\omega_{m-1}+\omega_{m+1}).
$$
第二式先证明乘回 $r$ 的版本。$r=0$ 时交叉余量严格为零，$T$ 取极限 $D$，分解仍精确。此证明所需的是一阶一致界，未覆盖[命题 28](../normal-energy/moment.md)更细的二阶余项。

## 形式化链条

| 文件 | 可核查的步骤 |
|---|---|
| [Fringe](Passive/Fringe.lean)、[OrderError](Passive/OrderError.lean)、[CrossError](Passive/CrossError.lean) | 正弦整数平移、中心估计、相干差分、逐级误差和极限核等式 |
| [PixelIntegral](Passive/PixelIntegral.lean) | 概率测度积分、可积性、二阶矩退化、精确分解和积分误差 |
| [Envelope](Passive/Envelope.lean)、[Crop](Passive/Crop.lean) | 任意整数区段的 $\omega$ 和不超过 6，双向矩形截窗、加权 Cauchy 不等式与 Schur 界 |
| [OpticalBounds](Passive/OpticalBounds.lean) | 强度和交叉核的欧氏算子误差分别至多 $48r,216h$，极限核范数至多 12，实际前两列与错位嵌入 |
| [ApertureModel](Passive/ApertureModel.lean) | 从同一个归一化算子得到 (36) 的每一列以及 (38) 的分子表示。interference 包含交叉项中的因子 2 |
| [ApertureCaps](Passive/ApertureCaps.lean)、[PhysicalSize](Passive/PhysicalSize.lean) | 三个坐标距理想状态各至多 $6h$，相容集直径至多 $12h$。算子和斜率扰动可用 $4(48r+198h)\le984h$ 控制 |
| [IntegralRisk](Passive/IntegralRisk.lean) | 上述阈值保证收缩、投影及端点分离，调用 shift_risk 得出联合双边界 |

直径的粗上界只用于检验小量条件，风险公式保留实际相关直径。平凡的全零直径、完全对准、谱比区间以零为左端点等情形无需排除。
