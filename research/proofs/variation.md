# 定理 14 的变分证明

这里只研究条件副路模型的长窗极限。[原文](../normal-energy/satellite.md)式 (28) 涉及对能量下确界求导。下面的证明沿双曲坐标同时比较两条相反的试探路径。所用耦合只在证明中构造，未增加标定状态或读数。

## 圆盘能量的中点不等式

令 $I,J,L$ 为 $[0,1/2]$ 内三个非退化闭区间，$C(x)=(1+x)/(1-x)$。记 $V(I)$ 为区间上概率测度的最小圆盘 Green 能量，对角线按所有整数上截断同时定义。若
$$
C(L_a)^2\le C(I_a)C(J_a),\qquad C(L_b)^2\ge C(I_b)C(J_b),
$$
则 [Lean 定理](Passive/OvalConvex.lean) 给出 $2V(L)\le V(I)+V(J)$。当两端取等时，这就是对双曲坐标 $\tfrac12\log C$ 取中点。由 [Möbius 不变性](Passive/OvalRim.lean) 和[连续性估计](Passive/OvalContract.lean)，在实轴上这也给出关于双曲长度的凸性。Lean 直接验证的是上述有限中点不等式。

**证明。** 先用弱紧性取[同时达到所有截断上界的概率](Passive/OvalAttain.lean)。用同一个 $(0,1)$ 上的均匀参数，构造两者的[非降分位数函数](Passive/OvalCouple.lean) $x,y$。令 $C(z)^2=C(x)C(y)$，则 $z$ 非降、取值于 $L$。

对一对有序参数，记三条曲线的伪双曲距离为 $r,s,t$，即 $r=(x_2-x_1)/(1-x_1x_2)$ 等。因 $C(r)=C(x_2)/C(x_1)$，得到 $C(t)^2=C(r)C(s)$，即
$$
(r+s)(1+t^2)=2t(1+rs).
$$
由算术几何平均不等式得 $(\sqrt{rs}-t)(1-t\sqrt{rs})\le0$，故 $rs\le t^2$。见[距离代数](Passive/OvalCayley.lean)和[有序配对](Passive/OvalMidpoint.lean)。

关键是截断层数。取 $u=\exp(-n)$，则
$$
\max(u^2,r)\max(u^2,s)\le\max(u,t)^2.
$$
当一侧取截断值时，另一侧至多为 1。其余情形由 $rs\le t^2$ 得到。[取负对数](Passive/OvalDouble.lean) 后对两个独立均匀参数[积分](Passive/OvalPush.lean)，中点第 $n$ 层受两侧第 $2n$ 层的平均控制。此论证包括距离为零的情况，无须给 $\log 0$ 赋有限能量。对所有 $n$ 使用同一个 $z$ 的分布即得结论。

## 式 (28) 的定量版本

固定 $0\le a<b\le1/4,\ 0\le\ell\le1$，令 $\mu$ 是任一达到 $V([a,b])$ 的概率。写
$$
A(s,t)=st+\frac{s^2+t^2}{1-st},\quad B(s,t)=\frac{1+st}{1-st},\quad
M_\ell=\iint (A-\ell B)\,d\mu\,d\mu .
$$
对 $0\le\eta\le1/64$，以 $Q_\eta$ 表示固定通量参数下式 (27) 的最小能量。[定量结论和右导数](Passive/OvalEquation28.lean) 为
$$
|Q_\eta-Q_0-\eta M_\ell|\le
\left(110+\frac{6144}{b-a}\right)\eta^2,\qquad Q'_{0+}=M_\ell .
$$
又有[积分恒等式](Passive/OvalMean28.lean)
$$
\overline B\ge 1,\qquad
\frac{\overline A}{\overline B}=\frac{a^2+ab+b^2-a^2 b^2}{1+ab}=\ell_*,
\qquad M_\ell=(\ell_*-\ell)\overline B.
$$
这里横线表示对 $\mu\otimes\mu$ 积分。恒等式对任一极小概率成立，证明没有使用其唯一性。取 $\ell=1$，因 $\ell_*<1$，导数的唯一性也确定了 $\overline B$ 的值与极小概率的选择无关。显式余项在 $b-a\downarrow0$ 时变大，不能据此交换区间缩小与强度趋零的极限。

**证明。** 置 $u(x)=(\ell x-x^3)/(1-x^2)$。对符号任意的 $|e|\le1/64$ 取[试探映射](Passive/OvalFlow.lean)
$$
T_e(x)=\frac{x+e u(x)}{1+x e u(x)},\qquad C(T_e(x))C(T_{-e}(x))=C(x)^2 .
$$
负号只服务于圆盘比较，不代表物理副路强度可以为负。令 $D=(u(t)-u(s))/(t-s)$，在对角线上取[分式消去后的连续值](Passive/OvalScore.lean)。写 $H=(1-st)D$，$J=(t-s)^2D/(1-st)$，$P(h)=1+eh-e^2u(s)u(t)$。有 $|H|,|J|\le4$，$J-H=A-\ell B$。将 $T_e(t)-T_e(s)$ 和 $1-T_e(s)T_e(t)$ 通分，[分子](Passive/OvalRatio.lean)分别为 $(t-s)P(H)$ 和 $(1-st)P(J)$。由[对数界](Passive/OvalFactor.lean)
$$
P(h)\ge1/2,\qquad eh-51e^2\le\log P(h)\le eh+e^2
$$
可知 $T_e$ 严格递增，且 $n$ 层的新核至多为 $n+1$ 层的原核加 $e(A-\ell B)+52e^2$。[截断证明](Passive/OvalTangent.lean) 包含 $s=t$。

推送 $\mu$ 得 $V(T_e I)\le V(I)+e M_\ell+52e^2$，其中 $I=[a,b]$。对 $-e$ 同样成立。[中点不等式](Passive/OvalSym.lean) 将反向上界变成正向下界，故 [绝对余项至多 $52e^2$](Passive/OvalEnvelope28.lean)。即使没有关于最优分布随形状变化的正则性定理，也已得到双侧定量控制。

当 $e=\eta\ge0$，[试探端点](Passive/OvalMatch28.lean) 与原模型多项式端点 $\psi_\eta((1+\ell\eta)x)$ 相差至多 $48\eta^2$。两区间的伪双曲长度均至少 $(b-a)/8$，[长度之差](Passive/OvalRadius28.lean) 至多 $384\eta^2$。因此两圆盘能量相差至多 $6144\eta^2/(b-a)$。加上[椭圆转圆盘](Passive/OvalFamily.lean)的 $3649\eta^3\le58\eta^2$，得到所述界。最后在原有[临界二次阶](Passive/OvalOrder.lean)代入 $\ell_*$，右导数必须为零，分离两项积分就得到比值。

[复算](verify_variation.py)以有理数检验了 136 次端点反射。它用圆盘的光滑核 $\log(1-st)$ 独立离散出权重，以 24 和 48 个节点核对两个积分，再用椭圆幂和程序复算五个区间、四个通量、七个强度的能量差。数值阈值只用于这些样本。

## 临界通量的精确二阶系数和噪声遮蔽

以下固定 $\ell=\ell_*$。令 $K=(b-a)(1+ab)$，$G$ 为端点变化量的二阶系数。为避免和椭圆积分记号混淆，下面给出完整定义。记 $s_x=\psi_\eta((1+\ell\eta)x)$，
$$
\Delta_\ell=(s_b-s_a)(1-ab)-(b-a)(1-s_as_b)
=\eta K(\ell-\ell_*)+\eta^2 G_\ell+O(\eta^3).
$$
令 $v_x=\ell x-x^3,\ w_x=2x+x^5-3\ell x^3$，则
$$
G_\ell=(w_b-w_a)(1-ab)+(b-a)(a w_b+v_a v_b+w_a b),\qquad G=G_{\ell_*}>0.
$$
[展开](Passive/OvalEndpoint.lean)和[临界正性](Passive/OvalSign.lean)已在端点分析中给出。[二阶定理](Passive/OvalQuadratic.lean)把系数直接表示为
$$
\boxed{\displaystyle \lim_{\eta\downarrow0}\frac{Q_\eta-Q_0}{\eta^2}
=-\frac{G}{K}\overline B.}
$$
这是二阶展开系数，未断言二阶导数在邻域内连续。对足够小的正 $\eta$，记 $r_\eta$ 为使 $Q_{\eta,r_\eta}=Q_0$ 的唯一通量参数。结合[已有翻号点估计](Passive/OvalDrift.lean)，有
$$
\frac{r_\eta-\ell_*}{\eta}\longrightarrow -G/K,\qquad
\frac{Q_{\eta,\ell_*}-Q_0}{\eta(r_\eta-\ell_*)}\longrightarrow\overline B .
$$
这里 $r_\eta$ 是一族条件模型的比较参数，结论没有提供在一台固定手机上改变通量的手段。

**证明。** 两端的伪双曲距离与初始距离之差恰为 $\Delta_\ell/[(1-ab)(1-s_as_b)]$。[距离变化极限](Passive/OvalAxis28.lean) 对临界通量除以 $\eta^2$，对 $\ell=1$ 除以自身强度。令参考强度为 $t=\eta^2G/[K(1-\ell_*)]>0$，则两条路径的[距离之差](Passive/OvalRescale.lean)为 $o(\eta^2)$。固定区间上，圆盘能量的连续性界与两端的三阶椭圆误差一起推出 [能量之差](Passive/OvalDifference.lean) 也是 $o(\eta^2)$。参考路径的一阶导数是 $(\ell_*-1)\overline B$，代入 $t$ 即得系数。此处无需使用椭圆积分闭式。

**与有限相机风险相接。** 令 $C=(G/K)\overline B>0$，$R_{\eta,i}$ 表示[式 (23) 相机](plateau.md) 在第 $i$ 个窗口上的最优最坏误差。采用平台窗口，$k_i\to\infty$，$1\le k_i<n_i$，读数比例极限位于 $(0,1/2]$ 或最终 $2k_i\le n_i-2$。两台条件相机使用同样的正噪声半径 $\epsilon_{\eta,i}$。对每个充分小的正 $\eta$，设 $-\log\epsilon_{\eta,i}/k_i\to\gamma_\eta\ge0$。若 $(Q_0-\gamma_\eta)/\eta^2\to\tau\in\mathbb R$，则 [Lean 风险定理](Passive/OvalNoise28.lean) 给出
$$
\boxed{\displaystyle
\lim_{\eta\downarrow0}\frac1{\eta^2}
\lim_{i\to\infty}\frac1{k_i}\log\frac{R_{\eta,i}}{R_{0,i}}
=\min(C,\max(0,C-\tau)).}
$$
内层极限由[固定强度风险定理](Passive/OvalPenalty.lean)给出。无噪时直接得到 $C$。正噪声下 $\tau\le0$ 时保留全部二阶损失，$0<\tau<C$ 时保留 $C-\tau$，$\tau\ge C$ 时归零。归零只说明这个尺度上的指数差消失。这里没有交换两个极限，也没有把长窗结论外推到固定分辨率。

[数值检查](verify_variation.py)复算 35 个翻号点和 175 个指数截断值，包括两个分界点，未模拟有限读数下的真实手机。$[0,1/4]$ 上得到 $\overline B\approx1.032929996013$，$G/K=255/128$，$C\approx2.057790226432$。两个小数由离散积分给出。
