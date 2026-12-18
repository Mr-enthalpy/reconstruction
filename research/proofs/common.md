# 定理 27　同一谱比下的共同法向与联合风险

2026-12-18 · 从[定理 17](coherent.md)抽出一个与具体核无关的有限维结论。它给出一种由标定相容集和目标共同决定的误差分配。在有界逆、横截和局部条件下，沿观测超平面内部的算子变化只进入适用条件。改变超平面方向的部分才进入风险量级。物理假设是场景经过特定约束后可用实仿射算子族表达。此处没有从 Axon 20 强弱格点、单点标定或倾转运动推断这一假设。

## 问题与结论

给定一次标定记录及其误差约束，保留非空相容集 $\Theta$。对 $\mu\in\Theta$ 写
$$
K_\mu(t)=S_\mu+tD_\mu:\mathbb R^d\to\mathbb R^n,\quad
t\in I=[a,b],\qquad X=\{x\ge0:x_o\ge1,\ \|x\|_2\le2\}.
$$
$o$ 是指定亮度锚点。目标仅为标量谱比 $t$，未知的 $x$ 为非负空间亮度。观测为 $K_\mu(t)x+e$，$\|e\|_2\le\epsilon$，$\epsilon\ge0$。先加噪，再取 $k$ 个固定线性读数。$J$ 为对读数及任意解码器取下确界的最坏绝对误差。[Experiment](Passive/Experiment.lean) 定义了这些量，[Euclid](Passive/Euclid.lean) 证明线性泛函表示与存储 $k$ 个坐标等价。

[Regular](Passive/Experiment.lean) 要求所有状态和谱比有一致常数 $L\ge1,\tau>0$。算子及斜率范数至多 $L$，单位法向 $N_\mu(t)$ 消去所有列，在其正交补上存在范数至多 $L$ 的右逆 $B$。且
$$
|\langle N_\mu(t),D_\mu x\rangle|\ge\tau\quad(x\in X),\quad
2\tau\le b-a,\quad 2\tau L^2\le1/2.
$$
这些是可检验的数学假设，包括像空间恰好余维一。允许任意法向符号。定义
$$
h_k=\inf_{\dim U\le k}\sup_{t\in I}\inf_{m\in U}
\sup_{\mu\in\Theta}\min_{\sigma=\pm1}\|N_\mu(t)-\sigma m\|_2 .
$$
**同一个 $t$ 的所有状态必须共用一个 $m$**。把求 $m$ 移入对状态的上确界只会得到曲线并集的普通宽度。满读出时普通宽度恒为零，文末实例中 $h_n$ 仍严格为正。Lean 的 [Common](Passive/Common.lean) 用 $U=\operatorname{range} A$ 和一致误差上界的下确界表述，不要求最优权重存在。

[Readout](Passive/Readout.lean) 的 global_upper 证明 $\tau J\le2L h_k+2\epsilon$。进一步，取 $\theta\in\Theta$，若 $b-a\le1$ 且满足以下 [Local](Passive/Orientation.lean) 条件
$$
\begin{aligned}
&0\le R\le1/8,\quad 2R\le b-a,\quad
\sup_{\mu,t}\|K_\mu(t)-K_\theta(t)\|\le\delta,\quad \delta\ge0,\\
&M=1/\tau+L(1+2L/\tau),\quad
M(\delta+2RL)\le1/2,\quad 2M\delta\le R/2 ,
\end{aligned}
$$
则 common_risk 给出
$$
\boxed{\qquad \tau S/36\le J\le 2LS/\tau,\qquad S=\min(b-a,h_k+\epsilon).\qquad}
$$
不要求连续参数化、标定分支连通或跨状态预先定向。常数没有优化。缩小 $\tau$ 会增加 $M$，故须同时复核局部条件。定理不决定如何从未量化的暗场或鬼影误差得到 $\Theta$。

## 证明与可复核入口

**直接上界。** 两个场景的读数相同，真值分别为 $t,s$，状态为 $\mu,\nu$。选 $s$ 处误差至多 $q$ 的共同法向 $m$，则两幅带噪图与 $m$ 的内积相同，且 $\|m\|\le1+q$。第二幅净图被 $N_\nu(s)$ 消去。第一幅净图与 $N_\mu(s)$ 配对后绝对值至少为 $\tau|t-s|$。两幅净图范数至多 $2L$，故
$$
\tau|t-s|\le4Lq+2(1+q)\epsilon.
$$
每组读数用相容谱比上下端的中点解码。取下确界并用 $h_k\le1$ 即得全局上界。另可直接报 $I$ 的中点。

**压缩造成的严格同读数。** 固定 $\theta,t$，简写 $Ny=\langle N_\theta(t),y\rangle$。任取读数核中 $\|p\|\le1$，选 $\sigma=\pm\tau$ 使 $t+\sigma Np\in I$。[Kernel](Passive/Kernel.lean) 使用
$$
Az=\sigma B[(Np)D_\theta z-(ND_\theta z)p],\qquad
w=A(e_o+(-w)_+).
$$
括号内严格被 $N$ 消去，$\|A\|\le1/2$。在单位球上收缩，两个场景 $e_o+w_+$ 和 $e_o+(-w)_+$ 均合法，所成图之差在读数核内。没有除以可能为零的 $Np$。对任意达到半径 $r$ 的方案，[Distortion](Passive/Distortion.lean) 由此得 $\tau W\le2r$，其中 $W$ 是名义单位法向曲线的普通 $k$ 宽度。仅考虑同场景的噪声也给 $\tau\min(1,\epsilon)\le2r$。[Joint](Passive/Joint.lean) 的 fixed 单独给出固定状态的双边风险界。

**从相容算子到法向误差。** 定义
$$
\Delta=\sup_{\mu,t,x\ge0,\|x\|=1} |N_\theta(t)^\top K_\mu(t)x|,
\qquad
\Sigma=\sup_{\mu,t}\sqrt{1-\langle N_\theta(t),N_\mu(t)\rangle^2}.
$$
[Angle](Passive/Angle.lean) 和 [Common](Passive/Common.lean) 证明
$$
\Delta\le L\Sigma,\quad \Sigma\le2L\Delta,\quad
W\le h_k\le W+2\Sigma,\quad \Delta\le2Lh_k .
$$
第一式投影掉实际法向。反向用实际右逆拉回名义法向在实际像空间内的投影，再拆成正负两部分。最后两组界由单位法向选符号、三角不等式与两次配对得出。

**端点也能检出横向偏差。** [Orientation](Passive/Orientation.lean) 对每个 $t$ 选择名义法向使 $ND_\theta e_o>0$。由 $X$ 凸及横截性，$ND_\theta x\ge\tau$ 遍及 $X$。两端算子差给
$\|(D_\mu-D_\theta)x\|\le4\delta/(b-a)\le\tau/2$。因而校准集中每个状态都朝同一侧穿过此超平面。

取 $x\in X,\ \|x\|\le3/2$。[Augment](Passive/Augment.lean) 从右逆及横截条件构造 $[K_\theta(t),D_\theta x]$ 的右逆，范数至多 $M$，另一状态同理。[Endpoint](Passive/Endpoint.lean) 交换两状态各做一次非负修正，得
$$
K_\mu(t)(x+w_-)=K_\theta(t+u)(x+w_+),\quad
K_\theta(t)(x+q_-)=K_\mu(t+v)(x+q_+).
$$
这里 $w_-=(-w)_+$，四个修正量的范数或绝对值均不超过 $R$。令 $z=NK_\mu(t)x$。对两式作用 $N$，得到 $|z-uB_1|,|z+vB_2|\le\Delta R$，其中 $0\le B_i\le2L$。若一次试验仍在区间内，对应位移至多 $2r$。若两次都越界，由 $2R\le b-a$ 两位移只能同号，故 $|z|\le\Delta R$。统一得到 $|z|\le\Delta R+4Lr$。

[Intrinsic](Passive/Intrinsic.lean) 的 cone_test 在 $e_o$ 和 $e_o+x/(2\|x\|)$ 处相减，得到 $\Delta\le4(\Delta R+4Lr)\le\Delta/2+16Lr$。该步无需随维数缩小的内球。合并前面的不等式有 $\tau h_k\le 2r+128\tau L^2r\le34r$，加噪声并截于先验长度即得下界。单独的 intrinsic 上界保留较强的定向假设，common_risk 已消除此假设。

## 相同法向族可以有不同的全局风险

以下为纸面反例，附[有理数检查](verify_common.py)。取 $I=[1/8,1/4]$、$d=1,n=k=2$、无噪，$K_{g,\gamma}(t)x=gx(\gamma t,1)$。名义状态 $(1,1)$，另一状态 $(g,\gamma)$，$\gamma=1+2^{-j}$。单位法向为 $(1,-\gamma t)/\sqrt{1+\gamma^2t^2}$，与 $g$ 无关。

* $g=1-2^{-i}$ 时，$x=1,x'=1/g$，$t=b,s=b/\gamma$ 严格同图。任意跨状态同图均满足 $t=\gamma s$，故精确半径为 $b(1-1/\gamma)/2$。取 $\tau=1/64,L=2,R=2^{-14},\delta=|g-1|+b|g\gamma-1|$，对 $28\le i\le36,\ 40\le j\le56$ 逐例满足局部条件。若仅改亮度而令 $\gamma=1$，算子距离仍正，风险降到零。
* 换成 $g=1/3$，第二个像素的区间 $[1,2]$ 和 $[1/3,2/3]$ 分离。先读出分支，再用像素比除以对应的 $\gamma$，风险为零。两台相机仍满足 Regular，取 $L=4,\tau=1/64$。两组的 $h_k$ 对每个 $k$ 完全相同，且 $\Sigma>0$ 推出 $h_k>0$。

因此脱离局部条件，亮度先验决定哪些标定分支能够混淆。只知道法向族无法推出全局正下界。上述例子为标量模拟，未使用系统 A 的核，也未验证系统 B 的物理模型。
