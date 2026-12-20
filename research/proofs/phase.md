# 居中相干项如何进入谱比端点

[推论 20](../normal-energy/domain.md) 的 [equation51](Passive/Corollary20.lean) 对每个固定 $0<b\le1/4$ 和任意 $\epsilon>0$ 给出同一个 $u>0$。只要 $0<p<u$、$0\le\eta<u$，对全部 $\ell\in[0,1]$、实相位 $\phi$ 和相容的域坐标，置 $q=\sqrt\eta\cos\phi$，则
$$
\left|\operatorname{arctanh}|\psi(-b)|-\operatorname{arctanh} b
-\frac{b}{1-b^2}\left[(\ell-b^2)\eta-J(-b)q\,p^2/3\right]\right|
\le\epsilon(\eta+|q|p^2/3).
$$
这包含 $\delta=0$，不需要将误差除以一个可能为零的量。使用 [rapidity](Passive/LandenClosed.lean) 的同一对数定义。若正文的坐标保持实轴并递增，则 $|\psi(-b)|=-\psi(-b)$。取模还允许任意整体旋转。

## 数学输入

[DiskChart](Passive/PhaseChart.lean) 指定有界开集 $U$，含 $0,-b$，有全纯映射 $\psi:U\to\mathbb D$、$\varphi:\mathbb D\to U$，满足 $\psi(0)=0$、$\varphi\circ\psi=\mathrm{id}_U$。要求每个边界点由式 (50) 在单位圆上取到。没有把边界上的函数值、边界导数或保形距离的一阶响应作为输入。此处未形式化 Riemann 映射存在定理，亦未证明相干曲线必围成这样的域。定理 19 的宽度结论须另证。

## 证明中的三个传递

1. [双边级数](Passive/PhaseSymbol.lean) 从积分得出。任取支撑在 $[-h,h]$ 的居中概率响应，记二阶矩为 $r$，交叉项使用含因子 2 的 interference。由绝对和界，$h\le1/100$ 时，[分母](Passive/PhaseRadial.lean) 满足 $|H|\ge1/2$，$|2C/H-rD|\le1200hr$。因此对 $\delta=\eta+|q|r\le1/100$，[边界](Passive/PhaseBoundary.lean) 满足 $|F(w)-w|\le23\delta$ 及
$$
\left|\log|F(w)|-\eta(\Re w^2-\ell)-qr\Re(D(w)/w)\right|
\le1500(\delta+h)\delta .
$$
2. [折叠](Passive/PhaseLift.lean) 把每项 $D_jw^{j-1}$ 的实部转成 $D_jz^{|j-1|}$ 的实部。任意有限截集在圆周上都由[同一绝对尾和](Passive/PhaseApprox.lean)控制。在 $-b$ 处得到已求和的 $J(-b)$，对数余项给出 $-J(-b)>0$。先固定截集再取小扰动，避免在圆外使用无穷幂级数。
3. 给定整函数 $P$，设边界上 $|\log|z|-\Re P(z)|\le e$。对 $g(z)=(\psi(z)/z)\exp P(z)$ 在零点作可去延拓。由 $|z||g(z)|\le\exp\Re P(z)$ 和[加权最大值原理](Passive/PhaseMaximum.lean)，$|g|\le e^e$。反向把 $z\exp(-P(z))$ 与 $\varphi$ 复合使用 Schwarz 引理，得 $|g|\ge e^{-e}$。此法只在域内使用 $\psi,\varphi$。[端点](Passive/PhaseInterior.lean) 与[反双曲正切导数](Passive/PhaseRapidity.lean) 再给出任意居中响应的一致余项。矩形概率律的均值与二阶矩由积分严格算出。

这些是共同格距、sinc 场模型中的条件结论。未据此辨识手机版图、相位或感光响应，也未从距离展开单独推出有限窗口风险。
