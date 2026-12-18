# 定理 13 的有限误差与形式证明

沿用[固定质量能量 (4)–(8)](../normal-energy/README.md)。$E$ 是非退化闭区间，严格在单位圆或固定椭圆 $\Gamma$ 的内部。按降序记正广义特征值，令
$$
P_{n,j}=-\frac1{n^2}\sum_{i=1}^j\log\lambda_i,\qquad
x_{n,k}=-\frac{\log\lambda_{k+1}}n .
$$
这些是消元法向曲线的谱量。由它们读出光谱风险还需原文的宽度比较和物理约化。未使用设备数据。

## 命题 32　不经过自由边界的有限误差

对所有 $0\le j\le n,\ n\ge2$，
$$
\left|P_{n,j}-F(j/n)\right|\le C\frac{\log n}{n} .
\tag{Q1}
$$
对固定 $0<\delta<1/2$，若 $\delta\le k/n\le1-\delta$，则
$$
\left|\frac{-\log\lambda_{k+1}}{2k}
-\frac{F'(k/n)}{2(k/n)}\right|
\le C_\delta\sqrt{\frac{\log n}{n}} .
\tag{Q2}
$$
同样的内点误差适用于带有 (4) 所述一致范数等价的 $-\log w_k/k$。圆上已有[更精确的分位点法](../normal-energy/readout.md)。这里的估计也包括椭圆，允许外部极小测度的支撑改变拓扑。常数依赖两集合的固定几何，未证明在区间退化或两集合相碰时仍一致。

### 固定每块点数的积分

记 $Z_{nj}$ 为原文 (8) 的分子积分，不含组合数。以下证明
$$
|\log Z_{nj}+n^2 F(j/n)|\le C n\log n .
\tag{Q3}
$$
把区间表示为 $m+s\cos\theta$，椭圆表示为 $w+\eta/w,\ w=e^{i\theta}$，两种基准测度都是均匀角测度的像。取 $r=1-n^{-2}$，给每个角独立加一个圆上的 Poisson 位移，其相对均匀测度的密度为
$$
p_r(t)=\frac{1-r^2}{|1-r e^{it}|^2},\qquad \sup p_r\le2n^2.
$$
它的第 $l$ 个 Fourier 系数为 $r^{|l|}$，从两列几何级数相乘可见。对区间可取任一个角度原像，反射位移同分布。平滑的概率推回原集合后相对原基准密度仍至多 $2n^2$。

对两点核 $K=-\log|z-z'|$，记 $\bar K$ 为独立位移后的期望，两个起始点即使相同也用独立位移。有
$$
\bar K(z,z')\le K(z,z')+C/n\quad(z\ne z'),\qquad
\bar K(z,z)\le C\log n .
\tag{Q4}
$$
证明如下。跨块核光滑，椭圆自作用分解中另有光滑项 $-\log|1-\eta/(ww')|$。位移弦长二阶矩为 $2(1-r)$，故光滑项误差为 $O(1/n)$。椭圆另有一个圆弦奇项，区间有两个，分别来自角度差和角度和，因为
$$
|\cos\theta-\cos\phi|=|w-w'||w-\overline{w'}|/2.
$$
每个奇项 $-\log|1-e^{i\beta}|$ 的期望是 $-\log|1-r^2 e^{i\beta}|$。可先把圆弦内部半径改成 $s'<1$，展开对数再取期望。令 $s'\uparrow1$，由 $|1-s'e^{it}|^2\ge s'|1-e^{it}|^2$ 和圆弦对数可积得支配收敛。若原弦长平方为 $d>0$，新平方为 $(1-r^2)^2+r^2d$，故代价至多 $-\log r$。不论 $d$ 为何，平滑后该项至多 $-\log(1-r^2)$。这也处理了区间端点处双重奇性。

上界取任意无碰撞构型，每个点的平滑概率各给质量 $1/n$。这仍是 (5) 中同一质量比例的可行测度。由 (Q4)，
$$
n^2 F(j/n)\le\sum_{i,l}\bar K(z_i,z_l)
\le\sum_{i\ne l} K(z_i,z_l)+O(n\log n).
$$
指数化给出被积函数上界。碰撞构型的乘积为零，不影响上界。

下界对极小测度分块归一后作相同平滑。质量为零的块任取基准概率且不抽点。混合能量至多 $F(j/n)+C/n$，因为原测度有限能量，独立配对无原子碰撞。分别独立抽取 $j,n-j$ 个点。记两块平滑概率的自能量为 $x,y$，互能为 $z$。非对角总能期望比 $n^2$ 乘混合能量少 $jx+(n-j)y$。$x,y$ 均有只依赖集合直径的统一下界，因此非对角总能期望至多 $n^2 F(j/n)+O(n)$。Jensen 给出乘积的期望下界。抽样密度至多 $(2n^2)^n$，故原积分至少为该期望除以 $(2n^2)^n$。这就证明 (Q3)，全过程没有除以趋零的块质量来估计误差。

### 从行列式到谱值

令 $V_{nj}=Z_{nj}/Z_{n0}$。由 (8) 的行列式恒等式及正特征值，
$$
\prod_{i=1}^j\lambda_i\ \le\
[z^j]\prod_{i=1}^n(1+z\lambda_i)
=\binom nj V_{nj}\ \le\
\binom nj \prod_{i=1}^j\lambda_i .
$$
故 $\log V_{nj}$ 与前 $j$ 项对数和相差至多 $n\log 2$。用 (Q3) 两次及 $F(0)=0$ 即得 (Q1)。

设 $a=k/n$，取此配比的极小测度分块归一得到的两份概率 $\mu,\nu$。保持它们不变，调节质量得到
$$
F(t)\le I(t\mu+(1-t)\nu)=F(a)+D(t-a)+B(t-a)^2,
\quad B=I(\mu-\nu).
$$
在给定内区间，$B$ 有统一上界。事实上混合能量由固定试验概率统一控制，核有统一下界，两自能量前的系数均至少为 $\delta^2$。由凸性和上接触得到 $D=F'(a)$。也可以完全从离散谱推出可微性，见下文。

任意 $l$ 满足
$$
(l/n-k/n)x_{n,k}\le P_{n,l}-P_{n,k},
$$
因为对数负谱值递增。取 $l=k\pm m,\ h=m/n$。仅需中心处的能量下界和两侧的上界，误差均为 $\epsilon$，即可得
$$
|x_{n,k}-D|\le Bh+2\epsilon/h .
$$
取 $m=\lceil\sqrt{n\log n}\rceil$，充分大时两侧都存在，代入 (Q1) 即得 (Q2)。有限多个较小的 $n$ 可放大常数。仅知部分积的统一误差时，直接逐项差分会把误差放大 $n$ 倍。

### 机器证明范围

* [Smoothing](Passive/Smoothing.lean) 证明圆弦的对数代价、对角项计数与独立抽样少掉的自配对估计。Poisson 平均、积分换序、能量极小者与 Jensen 应用为纸面证明。
* [Products](Passive/Products.lean) 对任意正降序数列证明首项积、对称和与积分比的对数夹逼，包含有限误差和由积分比极限到 (6) 的推导。
* [Quantile](Passive/Quantile.lean) 证明三点不等式及 (6) 到 (7)。给定任意移动指标 $k/n\to a$ 和固定比较比例 $t$，若 $F(t)-F(a)<(t-a)q$，则最终 $(t-a)(x_{n,k}-q)<0$。用二次上接触左右各选一个 $t$ 就得到 $x_{n,k}\to D$。再把离散支撑不等式取极限，得到下切线，结合上接触在 Lean 中推出实际导数。这个推导无需预设凸性或可微性。
* [Spectral](Passive/Spectral.lean) 中定理名为 `Passive.Quantile.from_integrals`。它将生成多项式的系数展开、积分比极限、(6)、导数和 (7) 串在一起。索引从零开始，有限谱在末项后常值延拓。仍显式要求 (8) 的积分恒等式、积分比极限和试验二次式。连续行列式展开以及 (Q3) 整体尚未形式化，不能将上述机器证明表述成全部定理 12–13 的验收。

## 定理 12 的内点风险

[Interior](Passive/Interior.lean) 中的 `Passive.Rates.interior` 从上述积分比假设直接推到固定线性读出、任意解码器的最优风险。另需固定区间、统一的 [Regular](Passive/Experiment.lean) 相机条件和
$$
l\sqrt{\lambda_{k+1}}\le w_k^{\rm unit}
  \le u k\sqrt{\lambda_{k+1}},\qquad l,u>0 .
$$
这里取单位法向的相对宽度。在内点比例，$n/k$ 有界且法向长度上下有界时，由 (4) 可得该比较，常数可以吸收 $\sqrt{2n}$ 与 $k$ 之比。[式 (4) 的 Lean 证明](arcsine.md)已覆盖普通 Gram 谱，并在纯错位相机中自动提供这一比较。广义谱仍需边界度量的证明。

令 $k,n\to\infty,\ k/n\to\alpha\in(0,1)$，噪声非负且 $\epsilon^{1/k}\to r$。记 $Q=F'(\alpha)/(2\alpha)$。则
$$
R_{k,d}(\epsilon)^{1/k}\longrightarrow
\min\{1,\max(e^{-Q},r)\}.
$$
[Rates](Passive/Rates.lean) 证明 $k^{1/k}\to1$，再由 (7) 夹出宽度极限。调用 [fixed](Passive/Joint.lean) 将宽度与实际风险比较，利用和在最大项与最大项两倍之间、常数取根趋于 1 的事实，得到上式。它无需对 $\epsilon=0$ 取对数。若 $Q\ge0$ 且 $r=\exp(-\gamma)$，$\gamma\ge0$，对正风险取负对数得到 $\min(Q,\gamma)$。$r=0$ 也包括非零但快于任意指数衰减的噪声。零噪声序列在 $k>0$ 时根恒为零。$k/n$ 趋于 0 或 1 的情形还需原文独立的端点论证。
