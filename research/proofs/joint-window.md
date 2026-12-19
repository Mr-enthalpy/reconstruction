# 断开的副路标定集如何进入真实读出风险

沿用[式 (23) 的条件相机](plateau.md#式-23-的非负场景风险)，在同一被动观测内同时考虑有限读数、前置噪声和未知副路强度。[定理 15 的区间版本](satellite.md)允许两个物点。下述推广允许任意非空相容集，要求至少三个物点。谱比区间 $0\le a<b\le1/4$ 和通量关系 $0\le\ell\le1$ 固定，每个状态共享所有合法场景。这里的标定状态变量仅为副路相对强度。相容集的取得仍须另有标定证据。

## 两个状态间的一整段同像差

任取两个相容状态 $0\le e<f\le1/64$，令 $B=b-a$。任意
$$
0\le w\le\min(B,(f-e)/9)
$$
都可以成为同一整幅图像的谱比差。令 $t=a+w,\ s=a,\ u=(1+\ell e)t,\ v=(1+\ell f)s$，再令 $r=(u-v)/(f-e)$。取
$$
x=\tfrac98(1+e)(1+f+vr,\ r+v,\ 1,\ 0,\ldots),\qquad
y=\tfrac98(1+f)(1+e+ur,\ r+u,\ 1,\ 0,\ldots).
$$
[三物点引理](Passive/OvalTriple.lean)将这两向量代入同一有限窗口。除共同系数 $9/8$ 外，后面三行都是 $1+e+f+uv+(u+v)r,\ r+u+v,\ 1$。第零行之差为 $u-v-(f-e)r=0$。所有其他行均为零。最左泄漏在窗口之外，证明中没有使用该样本。

[可行性](Passive/OvalPair.lean)的关键是 $r=(1+\ell e)w/(f-e)-\ell a$ 可以为负。由 $u,v\ge a$、$-\ell a\le r\le1/8$，两个第二坐标依然非负。两场景的前三项均分别落在 $[1,4/3],[0,1/2],[0,6/5]$ 中，因此满足场景的欧氏球和亮度要求。

## 直径的作用

设 $E$ 为任意非空副路相容集，$\Delta=\sup_{e,f\in E}|e-f|$。[最坏风险下界](Passive/OvalDiameter.lean)对任何噪声半径、任何固定线性读数预算和任意解码器给出
$$
J_E(\epsilon)\ge\tfrac12\min(B,\Delta/9),\qquad
\boxed{\Delta\ge9B\ \Longrightarrow\ J_E(\epsilon)=B/2.}
$$
直接对所有可达半径使用上确界性质，允许开集、断开集和不取到直径的集合。上界 $B/2$ 由常数中点解码得到。常数 9 是充分证书，尚未优化。直径足够大时即使无噪全图也无法把最坏风险降到先验半径以下。

取任意 $e_*\in E$，记 $R_*(\epsilon)$ 为该已知状态下的最优风险。[算子差](Passive/OvalDeviation.lean)等于
$$
K_e(t)-K_f(t)=\frac{e-f}{(1+e)(1+f)}
\big[L-S+(\ell-1)t E_0\big].
$$
场景范数至多 2，故 $R_*(\epsilon)\le J_E(\epsilon)\le R_*(\epsilon+6\Delta)$。下界使用相容集中保留的标称状态。上界将同一读出和解码器直接用到联合问题，不要求重构另一幅场景。加上同像下界和[有限噪声比较](reversal.md#同时控制所有窗口与噪声水平)，对于传感器长度 $n=d+4$、读数 $k<n$，[双边定理](Passive/OvalJoint.lean)给出
$$
W=\max(R_*(0),\min(1,\epsilon+\Delta)),\qquad
W/C\le J_E(\epsilon)\le C W,\qquad C=12(64/B)^2.
$$
该比较不能把标定偏差当成独立传感器噪声。它来自两种机制，一方面是同一标称相机可以容纳的算子误差，另一方面是不受后续读出选择影响的严格同像对。

## 同时允许标定集、窗口和噪声随预算变化

固定一个共同状态 $e_*$，记 $Q_*$ 为[读出比例指数](reversal.md)，沿用其中的截断函数 $T$。[全相容集定理](Passive/OvalJointLimit.lean)证明
$$
\forall \delta>0\ \exists K\ \forall k\ge K,\ n>k,\ n\ge4,\ \epsilon\ge0,\
e_*\in E\subset[0,1/64],\qquad
\left|-\frac{\log J_E(\epsilon)}{k}
-T_{k,\epsilon+\Delta}(Q_*(k/n))\right|<\delta .
$$
用有限 $k$ 的无噪标称风险指数代替 $Q_*$ 时，误差至多 $\log C/k$。对任意集合都能选择标称状态，但此处统一的 $K$ 仍允许依赖固定的 $e_*$。没有声称对任意漂移的标称相机一致收敛。

独立[精确复算](verify_oval_joint.py)把每个物点向三个探测位置分配通量，丢弃左侧越界项。4320 组有理数检验全部逐像素相等，其中 864 组覆盖谱比两端，1560 组有 $r<0$。这是条件模型的代数检查，未引入系统 B 的新测量。
