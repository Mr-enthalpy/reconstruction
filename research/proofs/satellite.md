# 定理 15 的联合误差与一个有理同像对

本篇与 [式 (23)、(31)](../normal-energy/satellite.md) 采用完全相同的两带位移、零延拓、左副路裁窗、非负场景、前置欧氏噪声与入射谱比。记 $0\le a<b\le1/4$，$0\le\ell\le1$，$d\ge2$，$0\le\eta\le\eta+\Delta\le1/64$。允许的状态为整个区间 $[\eta,\eta+\Delta]$。相容场景不因状态而异。$\epsilon\ge0$。取任意固定映射 $L$ 作用在本帧数据上，可为压缩投影，也可为恒等映射。设 $R_J^L(\epsilon)$ 和 $R_\theta^L(\epsilon)$ 分别为未知状态和已知 $\theta$ 的最坏最优误差。用可达半径 Can 表达上下界。全图只读 $0,\ldots,d$，外部坐标规定为零。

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

## 与原定理的界线

将上述固定读出的界对所有 $k$ 行读出分别取下确界，在纸面上再接入[已知副路的法向宽度界](../normal-energy/satellite.md)，即可恢复 (31) 的量级。如果只对全图求逆，文首两界已经给出同阶比较。在任意压缩比例下，从已知状态的带噪最优值换成无噪最优值加噪声仍需已知状态的宽度定理。该环节及对读出取下确界尚未在 Lean 中完成，不能把本篇描述成已形式化 (31) 的全部内容。

[复算脚本](verify_gaps.py)另核查 216 对有理数，包括 $\delta=0$、通量两端、场宽截断与 $d=2$。均为离线条件模型，没有使用手机数据。
