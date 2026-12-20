# 有限阵列上，信息损失为什么会有两个不同的指数？

2026-12-17 · 单次被动观测。前文[法向曲线定理](../shared-readouts/width.md)给出了两端极限，这里给出中间每个比例的极限。关键变量是两个集合上分别允许多少质量。一个集合由待分离的光谱参数决定，另一个由像素读数的噪声度量决定。

## 1　结论与物理来源

沿用前文 (7)。$d$ 个非负物点，第一条谱线在格点 $j$ 贡献 $t x_j$，另一条在 $j+1$ 贡献 $x_j$。$x_0\ge1,\ \|x\|_2\le2$，$t\in E=[a,b]$，$0\le a<b\le1/4$。接收 $n=d+1$ 个像素，任取 $k$ 个固定线性投影，后处理任意，目标为 $t$，误差为最坏绝对误差。场景噪声先于压缩，欧氏半径 $\epsilon$。记最优风险为 $R_{k,d}(\epsilon)$。考虑 $1\le k\le d$。$k=n$ 保留全图，另用前文定理 10。[分位点算法](readout.md)进一步给出了实际权重和对变化比例一致的有限阵列上下界。没有改变照明、屏幕、帧数或读取被遮挡的通道。

这是两个谱线通道相对错开一格的条件模型。格点上的独立强度叠加、已知相对几何、完整收集及公共谱比需要另外验证。系统 B 的级次几何不能直接给出这些结论，参见[实验证据边界](../../docs/evidence.md)。[弱副路](satellite.md)一篇检验改变传播结构和标定精度的影响。[相干积分](coherent.md)从两带周期复透射构造该关系，并证明有限像素下强度与相位的联合偏差可以抵消一阶项。[命题 28](moment.md) 将像素权重推广到任意小支撑概率测度，给出交叉核的二阶余量与两个奇分量的稳定逆。

**定理 12。** 令 $k\to\infty,\ d/k\to\rho\in[1,\infty]$。存在函数 $Q$ 使
$$
\lim R_{k,d}(0)^{1/k}=e^{-Q(\rho)}.
\tag{1}
$$
若 $-\log\epsilon/k\to\gamma\in[0,\infty]$，则 $-\log R_{k,d}(\epsilon)/k\to\min(\gamma,Q(\rho))$。下文给出 $Q$ 的变分公式。[第二部分](circle.md)给出可计算的单参数表示，并证明下列性质。

令 $A=(1+a)/(1-a), B=(1+b)/(1-b)$，$m=A/B$，$m'=\sqrt{1-m^2}$，$K$ 使用模数约定 $K(r)=\int_0^{\pi/2}(1-r^2\sin^2\theta)^{-1/2}\,d\theta$。
$$
\begin{aligned}
Q(1)&=\operatorname{arccosh}\frac{2+a+b}{b-a},\\
\rho_*&=\frac{\pi B}{2K(m')},\\
Q(\rho)&=Q_\infty=\pi K(m)/K(m')\qquad(\rho\ge\rho_*),\\
Q(\rho)-Q_\infty&\sim\frac{(\rho_*-\rho)^2}{A^2+B^2-2}
\qquad(\rho\uparrow\rho_*).
\end{aligned}
\tag{2}
$$
[平台充要条件与精确区间](../proofs/onset.md)已有独立 Lean 证明，[严格单调性](../proofs/strict.md)另由首一多项式形式化证明。[左侧二次渐近](../proofs/quadratic.md)由圆弧势差互易性与固定端点的五次变形形式化证明。

$Q$ 在 $[1,\rho_*]$ 连续严格递减。因而此前得到的长阵列充分条件一般过强。以 $E=[0,1/4]$ 为例，原充分条件为 $\liminf d/k>2$，精确分界约为 $1.3120785012$，二次项系数为 $9/16$。随着相同读数预算要覆盖的阵列变长，压缩损失的指数底数由 $0.05572809$ 上升至 $0.06351039$，此后进入平台。这里比较的是 $k$ 次根极限，有限 $k$ 的风险和前因子仍可依赖 $d$。

[两带比值曲线定理](domain.md)进一步把圆与椭圆的长阵列结果推广到带无穷长尾和相干交叉项的两带强度核。它给出居中像素的临界通量修正，以及在确定光学条件下只需保留一个实数就能比较长阵列指数的证明。

## 2　法向函数的两个范数

将 $(-t)^j$ 的符号吸收进像素坐标。未归一化法向为 $p(t)=(1,t,\ldots,t^{n-1})^\top$。归一因子在 $[1,(1-b^2)^{-1/2}]$ 内。前文定理 10 已用非负同读数对证明
$$
R_{k,d}(\epsilon)\asymp\min(1,\epsilon+w_k),\qquad
w_k=\inf_{\dim U\le k}\sup_{t\in E}\operatorname{dist}(p(t),U).
\tag{3}
$$
常数与阵列长度无关。这一双向约化需要在改变光学关系时重新证明。

令 $\omega_E$ 是区间反正弦概率测度，密度 $1/(\pi\sqrt{(t-a)(b-t)})$。把
$$
G_n=\int_E p(t)p(t)^\top\,d\omega_E(t)
$$
的特征值按降序记为 $\lambda_1,\ldots,\lambda_n$。有
$$
\sqrt{\lambda_{k+1}}\le w_k\le\sqrt{2n}\sqrt{\lambda_{k+1}}.
\tag{4}
$$
对固定 $U$，最坏残差等于 $U^\perp$ 上单位系数向量产生的多项式的一致范数上确界。改成 $L^2(\omega_E)$ 范数时，最小最大原则给出左边。在缩放到 $E$ 的正交 Chebyshev 基上，次数小于 $n$ 的多项式一致范数不超过其二范数的 $\sqrt{2n}$ 倍，由 Cauchy–Schwarz 即得右边。因此取前 $k$ 个特征方向就是达到同一指数的一套固定权重。此结论在 $d/k$ 有界时直接可用，超长阵列另见 §5。

系数二范数同时等于多项式在单位圆 $\Gamma$ 上相对均匀概率测度 $\sigma$ 的二范数。圆由噪声度量引入。它不是额外采样的物理频率。下面允许更一般的情形。

* $p_j$ 是实系数、次数恰为 $j$ 的多项式，$j=0,\ldots,n-1$。$p(t)$ 的二范数在 $E$ 上下有与 $n$ 无关的正常数界。
* $\Gamma$ 为包围 $E$ 的单位圆，或椭圆 $z=e^{i\theta}+\eta e^{-i\theta},\ 0\le\eta<1$，$\sigma$ 为均匀角度的像。$B_n=\int_\Gamma p(z)p(z)^*d\sigma$ 一致正定且有界。共轭对称性使其为实矩阵。
* $G_n$ 仍按上式定义。改用广义特征值 $(G_n,B_n)$ 只改变 (4) 两侧固定因子。若范数等价常数仅满足 $\exp(o(n))$ 界，以下有限比例指数仍成立，只须相应检查物理约化 (3) 的常数。

## 3　由特征值的部分积得到受限能量

定义对数势及能量
$$
U^\xi(z)=\int\log\frac1{|z-w|}\,d\xi(w),\qquad
I(\xi)=\int U^\xi d\xi .
$$
对 $0\le\alpha\le1$ 定义
$$
F(\alpha)=\min\{I(\xi):\xi\ge0,\ |\xi|=1,
\xi(E)=\alpha,\ \operatorname{supp}\xi\subset E\cup\Gamma\}.
\tag{5}
$$
总质量固定。$I(\sigma)=0$，其势在闭区域内为零。圆上由对数级数可见。椭圆上用 $z(w)-z(v)=(w-v)(1-\eta/(wv))$ 和平均对数公式，再由调和性延入内部。有限能量的零质量有符号测度能量非负，等号只在零测度成立。可由 $\log(1/r)=\frac12\int_0^\infty(e^{-s r^2}-e^{-s})\,ds/s$ 截断后积分得出，常数项消失，高斯核严格正定。截断绝对值受 $|\log r|$ 控制。正有限能量测度间互能有限可由同一表示的 $s\ge1$ 部分及 Cauchy–Schwarz 得到。

故 $F(0)=0$，任意 $\alpha$ 的极小者唯一，存在性由紧性和截断核下半连续性给出。两种不同质量的极小者不同，所以 $F$ 严格凸。

**定理 13。** 对上述圆或椭圆情形，若 $j/n\to\alpha$，
$$
\frac1{n^2}\sum_{i=1}^j \log\lambda_i\ \longrightarrow\ -F(\alpha)
\tag{6}
$$
（此处用广义特征值）。因此 $k/n\to\alpha\in(0,1)$ 时
$$
-\frac1{2k}\log\lambda_{k+1}\ \longrightarrow\
Q(1/\alpha)=\frac{F'(\alpha)}{2\alpha}.
\tag{7}
$$

**证明。** $\det(B_n+zG_n)/\det B_n=\prod(1+z\lambda_i)$。由行列式展开及积分，$z^j$ 系数为
$$
{n\choose j}\,
\frac{\int_{E^j\times\Gamma^{n-j}}\prod_{r<s}|x_r-x_s|^2\ d\omega_E^j d\sigma^{n-j}}
{\int_{\Gamma^n}\prod_{r<s}|x_r-x_s|^2\ d\sigma^n}.
\tag{8}
$$
两边共同的首项系数乘积平方和 $1/n!$ 消去。系数夹在前 $j$ 个特征值之积与其 $\binom nj$ 倍之间，因此只需计算分子积分的对数除以 $n^2$。分母是 $\alpha=0$ 的同一极限。

上界取最大乘积构型，抽经验测度弱收敛子列。对 $\log(1/|z-w|)$ 在高度 $L$ 截顶，对角线多计 $L/n$。先令 $n$ 趋无穷再令 $L$ 趋无穷，得上界 $-F(\alpha)$。下界先取两块上相对基准有有界密度的概率测度 $\mu,\nu$，各自独立抽取 $j,n-j$ 点。若两密度上界为 $C$，原积分至少为该期望的 $C^{-n}$ 倍。Jensen 给下界 $-I(\alpha\mu+(1-\alpha)\nu)$，对数除以 $n^2$ 后同块少算自配对的误差趋零。

这类有界密度足以逼近极小者。区间用 $t=c+r\cos\theta$ 提升到对称圆，椭圆直接用角参数。两者的对数核都拆成圆上的 $-\log|e^{i\theta}-e^{i\phi}|$、反射项或光滑项。具体地，区间另有 $-\log|e^{i\theta}-e^{-i\phi}|$ 和常数，椭圆另有 $-\log|1-\eta e^{-i(\theta+\phi)}|$。角度与 Poisson 核卷积，圆对数能量 $\sum_{l\ge1}|\widehat\mu_l|^2/l$ 中每项乘 $r_0^{2l}$，$r_0\uparrow1$ 时收敛。该级数恒等式也可先在半径 $r_0$ 展开，再由 $|1-r_0 e^{i\theta}|^2\ge r_0|1-e^{i\theta}|^2$ 控制奇点取极限。跨块核连续。由此得到 (6)，包括端点。

在内点 $\alpha$ 把最优两块分别归一成 $\mu,\nu$。以这两份概率固定配比得到的二次函数 $I(x\mu+(1-x)\nu)$ 在 $\alpha$ 处从上面贴住凸函数 $F$。故 $F$ 可微且
$$
F'(\alpha)=2\int U^{\xi_\alpha}\,d(\mu-\nu).
$$
由于负对数特征值单调，两侧用长度 $\lfloor h n\rfloor$ 的差商夹住单项，先用 (6) 再令 $h\downarrow0$ 即得 (7)。$\square$

## 4　长阵列平台的约束来源

按单位区间质量重标度，$\rho=1/\alpha$，令
$$
J(\rho)=\rho^2 F(1/\rho)
=\min_{\mu,\lambda} I(\mu-\lambda),\quad
\mu\in\mathcal P(E),\quad \lambda(\Gamma)=1,\quad\lambda\le\rho\sigma .
\tag{9}
$$
这里 $\lambda$ 是圆周或椭圆上的有符号测度。原外部正质量为 $\rho\sigma-\lambda$。减掉 $\rho\sigma$ 不改变能量，因为其势为零。$J$ 是非增凸函数，凸性来自对两组可行解作凸组合。由 (7)
$$
Q(\rho)=J(\rho)-\tfrac12\rho J'(\rho).
\tag{10}
$$
只要约束仍使 $J$ 严格下降，$Q$ 也严格下降。确实，对 $x<y$ 用 $J(y)-J(x)\le(y-x)J'(y)$ 及 $J'(x)\le J'(y)$ 即得，若 $J'(y)=0$ 可直接比较 (10)。

记 $\widehat\mu$ 是把 $\mu$ 扫到 $\Gamma$ 的调和测度混合，即每个 $t$ 以从 $t$ 看边界的调和测度替换。其边界势与 $\mu$ 相同。两类边界的显式构造分别见[圆](circle.md)及[椭圆](satellite.md)。能量正交分解为
$$
I(\mu-\lambda)=I(\mu-\widehat\mu)+I(\widehat\mu-\lambda).
$$
去掉上限后的唯一极小者为 $\mu_*$ 及 $\lambda_*=\widehat\mu_*$，其中 $\mu_*$ 极小化第一项（域内 Green 能量）。这是因为 $I$ 在总质量固定时严格凸，两个集合不相交。密度连续有界，于是
$$
\rho_*=\max_\Gamma d\widehat\mu_*/d\sigma,\qquad
J(\rho)=J_\infty\quad\Longleftrightarrow\quad\rho\ge\rho_*.
\tag{11}
$$
若 $\rho_*>1$，凸性保证在此之前严格下降。$\rho_*$ 由最拥挤处决定，不能用平均密度 1 代替。外部非负质量消失的区域，是**像素权重范数**这一约束在能量解中的体现，与光学透过率为零的区域不是同一个对象。

## 5　两个端点与算法解释

单位圆情形，$d/k\to1$ 时用未归一曲线的坐标截断单调性，将宽度夹在 $d=k$ 与 $d=\lceil(1+h)k\rceil$ 的宽度之间。前者由[前文 (8)](../shared-readouts/width.md) 给出指数 $Q(1)$，后者用 (7)。[圆弧解](circle.md)证明 $Q(1+)=Q(1)$。令 $h\downarrow0$ 即得。$d/k\to\infty$ 时截到首 $\lceil Lk\rceil$ 项的尾范数至多 $C b^{Lk}$。选 $L>\rho_*$ 且 $L\log(1/b)>Q_\infty$，则尾项不影响指数。这也避免对超指数增长的 $d$ 使用 (4) 中的 $\sqrt{2n}$ 损失。最后由 (3) 得到有噪极限。

因此，有限比例可直接用矩阵 $G_n$ 的主特征方向作固定读数，恢复时只需用[法向残差](../shared-readouts/width.md)搜索一个参数。超长阵列可先截断。这里的矩阵是光谱消元多项式的积分，并非场景样本的经验协方差。最小特征值极小，有限精度下不能用普通双精度特征分解直接验证指数。见[整数区间检验](verification.md)。

## 6　相关工作和证据

小特征值端点与 [Widom 和 Wilf 的 Hankel 矩阵研究](https://www.ams.org/proc/1966-017-02/S0002-9939-1966-0189237-7/S0002-9939-1966-0189237-7.pdf)相关。Vandermonde 积分与多组分能量已有[向量能量及大偏差理论](https://arxiv.org/abs/1301.1095)，也可参阅[加权多项式与 Gram 行列式讲义](https://www.math.unipd.it/~demarchi/Levenberg/paduacoursenotes.pdf)。这里直接证明所需的确定质量和特征值分位数结论。没有对上述工具或整组应用作优先权判定。本文、圆弧解与副路分析均为条件数学证明，未做形式验证或手机测量。
