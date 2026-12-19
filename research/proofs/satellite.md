# 定理 15 的联合误差与一个有理同像对

本篇与 [式 (23)、(31)](../normal-energy/satellite.md) 采用完全相同的两带位移、零延拓、左副路裁窗、非负场景、前置欧氏噪声与入射谱比。记 $0\le a<b\le1/4$，$0\le\ell\le1$，$d\ge2$，$0\le\eta\le\eta+\Delta\le1/64$。允许的状态为整个区间 $[\eta,\eta+\Delta]$。相容场景不因状态而异。$\epsilon\ge0$。取任意固定映射 $L$ 作用在本帧数据上，可为压缩投影，也可为恒等映射。设 $R_J^L(\epsilon)$ 和 $R_\theta^L(\epsilon)$ 分别为未知状态和已知 $\theta$ 的最坏最优误差。用可达半径 Can 表达上下界。全图只读 $0,\ldots,d$，外部坐标规定为零。

至少三个物点时，[三物点同像证明](joint-window.md)将标定状态推广到任意非空集合，给出风险达到先验半径的充分条件，并与式 (23) 的全窗口指数接通。

## 机器检查的结论

对区间内任意 $\theta$，有
$$
\max\left\{R_\theta^L(\epsilon),\,
  \frac{\min(\epsilon+\Delta,b-a)}{26}\right\}
 \ \le R_J^L(\epsilon)
 \ \le R_\theta^L(2\epsilon+9\Delta).
$$
准确地说，[Transfer](Passive/Transfer.lean) 中 restrict_state 和 transfer 分别把可达半径向左、向中间传递。[Satellite](Passive/Satellite.lean) 中 combined_lower 直接对未知状态下任何可达半径给出下界。另有全图上界
$$
R_J^{\mathrm{id}}(\epsilon)\le 7(\epsilon+\Delta)
$$
由 full_upper 给出。常数估计 $(a+b)/2$ 可进一步截顶至 $(b-a)/2$。

### 不解二次方程构造严格同像

令 $\delta=\min(\Delta,(b-a)/4)$，$t=(a+b)/2$，
$$
u=(1+\ell\eta)t,\qquad v=u-2\delta/5,\qquad s=v/(1+\ell(\eta+\delta)).
$$
取两幅只有前两格发光的物体，省略后续零坐标，
$$
x=(1+\eta)\left(5/4+v/2,\,1/2\right),\qquad
x'=(1+\eta+\delta)\left(5/4+u/2,\,1/2\right).
$$
第 1 号像素均为 $5/4+(u+v)/2$，第 2 号像素均为 $1/2$。第 0 号像素相减后只剩 $(5/4)(u-v)-\delta/2=0$。同时
$$
(1+\ell(\eta+\delta))(t-s)=\delta(2/5+\ell t),
\quad \delta/3\le t-s\le\delta .
$$
由此 $s,t$ 合法。两个第一坐标在 $[1,3/2]$，第二坐标在 $[0,3/4]$，故能量合法。这个选择保留了原证法中的同像机制，通过改变两边的共同基准亮度直接指定谱比差。Lean 的 pixels、two_scene、collision 和 hard_pair 覆盖逐像素等式、场景可行性、参数范围和任意后处理。可达半径必满足 $6r\ge\delta$。独立的 noise_pair 在同一状态下用单个单位物点改变谱比 $\min(\epsilon,b-a)$，由两像差也得 $2r\ge\min(\epsilon,b-a)$。合并即得文首常数。

### 全图稳定性和压缩后的传递

full_upper 不使用已知相机的压缩宽度。将 $x/(1+\eta)$ 记作 $X$，另一边类似得到 $Y$。有效谱比分别为 $u,v$，两个状态为 $\eta,\theta$。令 $G=\epsilon+|u-v|+|\eta-\theta|$。末端两项均为零，反向递推对每一项给出
$$
|X_i-Y_i|\le 11G/4
$$
因为 $|v|+|\theta|\le69/256$ 且 $2+(69/256)(11/4)<11/4$。第零行结合 $X_0\ge63/64$ 得 $|u-v|\le12(\epsilon+|\eta-\theta|)$，再换回入射谱比。见 recur。

transfer 另用同一场景在不同状态的**精确**算子差
$$
(A_\eta(t)-A_\theta(t))x
 =\frac{\eta-\theta}{(1+\eta)(1+\theta)}
 (L_- x-S x+(\ell-1)t E_0x).
$$
这里 $L_-$ 是向左一格裁窗、$S$ 向右一格、$E_0$ 为原地零延拓。括号内三项按平方和估计，能量至多 36。由 $(a+b)^2\le2a^2+2b^2$，替换名义状态后的误差能量至多 $2\epsilon^2+72\Delta^2\le(2\epsilon+9\Delta)^2$。于是保留相同数据、相同读出和相同解码器即可传递保证，无须假设 $L$ 连续。

## 带噪同读数对可以精确改造成无噪同读数对

以下固定一个已知状态 $\eta$。假定 $L$ 有一个性质，若 $Ly=Ly'$ 且 $f-f'=\kappa(y-y')$，则 $Lf=Lf'$。所有固定线性读出都满足。给定合法的带噪 $y,y'$，谱比分别为 $t,s$，且 $Ly=Ly'$。只需处理 $t-s>128\epsilon$。记
$$
u=(1+\ell\eta)t,\quad v=(1+\ell\eta)s,\quad g=u-v,\quad
\delta=g/1024,\quad w=(1+\eta)(y-y').
$$
从 $h_d=h_{d+1}=0$ 出发，
$$
h_j=w_{j+1}-v h_{j+1}-\delta(h_{j+1})_+-\eta h_{j+2},
\qquad j=d-1,\ldots,0 .
$$
这一步直接对**两幅图的差**消元。正部的作用是先指定较高谱比一侧要用哪部分场景，递推时把这部分的额外贡献一起扣除。

1. $t-s\le1/4$ 给 $\epsilon\le1$。每侧乘回分母后由三个平移项和噪声组成，平方和至多 64，故 $\|w\|_2^2\le512$。因 $v+\delta\le1/3$，三项平方和估计给
   $$
   \|h\|_2^2\le3\|w\|_2^2+(1/3+3/4096)\|h\|_2^2\le 1536+(1/3+3/4096)\|h\|_2^2 .
   $$
   从而 $\|h\|_2\le64$。
2. 令 $D_j=h_j-x_j+x'_j$。乘回分母的差分噪声 $e$ 每项至多 $4\epsilon<g/32$。递推给
   $D_j=g x_{j+1}+e_{j+1}-vD_{j+1}-\delta(h_{j+1})_+-\eta D_{j+2}$。
   若后两项偏差各不超过 $3g$，最后三个扣除项的绝对值之和至多
   $[3(65/256+1/64)+64/1024]g\le0.88g$。由 $x_{j+1}\le2$ 反推 $|D_j|\le3g$。在首行用 $x_0\ge1$ 则得到
   $$
   A=w_0-vh_0-\delta(h_0)_+-\eta h_1
   \ge (1-1/32-0.88)g\ge g/16 .
   $$
3. 取 $\kappa=\delta/A\in(0,1/64]$，构造
   $$
   X=e_0+\kappa h_+,\qquad X'=e_0+\kappa(-h)_+,\qquad
   t'=s+(t-s)/1024 .
   $$
   $e_0$ 在此为首个单位向量。两幅场景非负、第一坐标至少为 1，范数至多 2。由尾部递推及 $\kappa A=\delta$，所有行同时满足
   $$
   A_\eta(t')X-A_\eta(s)X'=\kappa(y-y').
   $$
   因此两个新的**无噪**场景同读数，保留原谱比差的 $1/1024$。该构造仅用于证明风险界，不要求解码器知道原场景对。

若同一个读出的无噪半径 $r$ 可达，则 $t-s\le2048r$。连同小差情形和反向比较，用同读数判据得到带噪可达半径 $\max(64\epsilon,1024r)$。以上对应 [Repair](Passive/Repair.lean) 的反向解及能量界、[Signals](Passive/Signals.lean) 的首行正下界、[Bridge](Passive/Bridge.lean) 的可行性和精确比例、[Nominal](Passive/Nominal.lean) 的 shrink 与 nominal_bound。该部分允许 $d=1$。

## 取遍读出并恢复 (31)

令 $R_0$ 为区间内任取一个名义状态 $\theta$ 的无噪最优风险，$J$ 为联合最优风险，均对 $k$ 行固定实矩阵和任意解码器取下确界。对 $d\ge2$，
$$
S=\min(b-a,R_0+\epsilon+\Delta),\qquad
S/27\le J\le1024 S .
$$
下界来自文首的两项，$R_0\le J$ 且 $\min(b-a,\epsilon+\Delta)\le26J$。上界先在名义状态下取任意可达半径 $r$，原矩阵获得 $\max(64(2\epsilon+9\Delta),1024r)$ 的联合保证。再用常数估计截顶。对所有 $r$ 取下确界时无需最优矩阵存在。令 $U=\min(1,R_0+\epsilon+\Delta)$，则 $(b-a)U\le S\le U$。[Risk](Passive/Risk.lean) 中 theorem15 与 equation31 分别证明统一界与原文的固定区间界。该证明不依赖法向宽度定理。常数未作最优化。

[有理同像对](verify_gaps.py)核查 216 对，包括 $\delta=0$、通量两端、场宽截断与 $d=2$。[独立的递推复算](verify_repair.py)检查 270 对有理数场景、欧氏伴随以及原差向量正交补的一组基。170 对的 $h$ 同时有正负项，417 个基行在原场景去噪后读数不同，改造后逐行精确相同。全部为离线条件模型，没有使用手机数据。
