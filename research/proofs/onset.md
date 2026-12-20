# 定理 12 式 (2) 的平台起点

[原命题](../normal-energy/README.md)中 $\rho=d/k$ 是渐近物点数与固定读数之比。Lean 的 $t$ 是读出质量 $k/(d+1)$ 的极限，有限 $\rho$ 时 $t=1/\rho$，无限长阵列对应 $t=0$。本页的 $t$ 与待估计的物理谱比区分使用。

**条件。** 两条谱线恰好错开一格、强度独立相加、共同谱比在 $0\le a<b\le1/4$ 内，场景、亮度下界和风险定义沿用定理 12。固定显示、一次被动观测。没有使用额外标定或设备采样。圆周分布是谱值极限问题里的辅助变量，不能解释成显示屏的透过率或衍射级次。

**已证明。** 令 $C(x)=(1+x)/(1-x)$，$A=C(a)$，$B=C(b)$，$m=A/B$，$m'=\sqrt{1-m^2}$，$K$ 以模数为参数。记 $V=\pi K(m)/K(m')$，$M=\pi B/(2K(m'))$。[exact_plateau 与 equation2_plateau](Passive/DiskEquation2.lean)给出
$$
1<M,\qquad Q(0)=V,\qquad
Q(t)=V\ \Longleftrightarrow\ tM\le1,\qquad
tM>1\ \Longrightarrow\ Q(t)>V,\quad 0\le t\le1.
$$
这里 $Q$ 是 [Long.Q](Passive/LongLimit.lean)。按原文比例，平台恰好为 $\rho\ge M$。[任意两点的严格比较](strict.md)还需用到有限窗口的行列式不等式。[单位圆自由边界](../normal-energy/circle.md)的完整支撑描述不在本证明范围内。[平台左侧二次渐近](quadratic.md)已另行形式化。

## 从非负分布到精确门槛

1. [零副路](Passive/DiskPeak.lean)逐层识别截断 Green 核，$P_j(x)=x^j$ 对所有 $j\ge1$ 成立。令 $m_j=\int x^j\,d\mu$，则 $2\sum_{j\ge1}m_j=\int C\,d\mu-1$。这里 $\mu$ 可以是区间上任意概率。
2. 对 $0<t<1$，圆周概率 $\nu$ 的余弦矩、正弦矩记为 $c_j,s_j$，角度方向与 [OvalAverage](Passive/OvalAverage.lean) 一致。由[平方分解](Passive/OvalSquares.lean)，第 $j$ 项缺口是
   $$
   \frac{((1-t)c_j+tm_j)^2+(1-t)^2s_j^2}{j}.
   $$
   [受限能量](Passive/DiskMass.lean) $F(t)\ge t^2V$。若等号成立，取已证存在的最优两块概率。比较每层截断能量、交叉项与圆周能量上界，得到内块必极小，且非负级数中每一项为零。[DiskDefect](Passive/DiskDefect.lean) 也证明了反向构造所需的圆周能量有限性。
3. **必要性允许奇异概率。** 对 $|z|<1$，$\Re(1-z)^{-1}\ge1/2$。取 $z=re^{i\theta}$ 展开并积分得 $\sum_{j\ge1}r^j(-c_j)\le1/2$。抵消条件要求 $-c_j=tm_j/(1-t)\ge0$，先限制任意有限项再令 $r\uparrow1$，得到[全阶障碍](Passive/DiskAbel.lean) $t\int C\,d\mu\le1$。这一步未假设 $\nu$ 存在密度。
4. **充分性包括等号。** 取任一圆盘极小者，由[三次变形与折叠](landen.md#平衡测度的-poisson-峰值)知 $\int C\,d\mu=M$。以均匀圆周概率为基准取
   $$
   D(\theta)=1-\frac{2t}{1-t}\sum_{j\ge1}m_j\cos(j\theta).
   $$
   [缩放构造](Passive/DiskDensity.lean)给出连续密度，积分为 1，满足所需全部矩。其最小值是 $D(0)=(1-tM)/(1-t)$。当 $tM=1$，密度允许触零。把两块概率提升至原参数空间可达能量下界。
5. [临界值范围](Passive/DiskThreshold.lean)给出 $A<M\le B$。[谱斜率](Passive/DiskSlope.lean)由式 (7) 和局部最小值推出平台上 $F'(t)=2tV$。零质量端用此前的长阵列充分界连接。对 $1/M<t\le1$，任取 $1/M<y<t$。$F(y)-y^2V>0$ 而在 $1/M$ 处差为零。[中值定理](Passive/DiskOnset.lean)给出某个 $z\in(1/M,y)$ 满足 $2z(Q(z)-V)>0$。由单调性 $Q(t)>V$，无需假设右端点可微。

## 只用根号和有理数的边界证书

[DiskAGM](Passive/DiskAGM.lean)把临界比例写为 $M=\pi/(2P(B,A))$，其中 $P$ 为[正实周期积分](landen.md)。从 $(u,v)=(B,A)$ 反复取 $u'=(u+v)/2$，$v'=\sqrt{uv}$。每一步保持临界值，且
$$
v\le M\le u,\qquad 0\le u'-v'\le (u-v)^2/(8v).
$$
这给出算术几何平均的区间算法。对 $[0,1/4]$，初对为 $(5/3,1)$。[DiskCertificate](Passive/DiskCertificate.lean)四次用有理数平方夹住根号，得到
$$
1.31207850121651849 < \rho_* < 1.31207850121651850.
$$
两个端点分别严格高于平台和恰在平台上。这是对渐近指数的判别，不能推断有限阵列能分辨如此接近的比例。

[独立脚本](verify_landen.py)以整数平方根和分数向外取整，并用五个区间的能量离散解核对临界点及两侧的 15 组密度、240 个复角矩。低于临界比例 $10^{-5}$ 时，带符号密度仍能通过这些矩的检验，但零角处为负，且 $r=1-10^{-7}$ 已违反必要条件。浮点复算未用于 Lean 的证明。

## 复核

在 [Lean 项目](README.md#复算与证明边界)下执行 `lake --no-cache build` 和 `../../.venv/Scripts/python.exe -B verify_landen.py`。本次 Lean 4.24.0 采用锁定依赖和已有编译缓存，3078 个构建任务通过。884 条公理输出均仅列出 `propext`、`Classical.choice`、`Quot.sound`，包括两个平台定理及两个有理区间定理。未发现未完成证明、额外公理或构建警告。三个研究目录的 39 个受版本控制的离线复算程序全部通过。
