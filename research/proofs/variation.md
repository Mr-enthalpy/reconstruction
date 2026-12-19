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
