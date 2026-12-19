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
