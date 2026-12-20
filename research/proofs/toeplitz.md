# 从圆周相位直接控制有限观测窗口

[定理 19](../normal-energy/domain.md) 的有限步骤可以完全留在有限维。这里给出从符号估计到 [窗口定理](Passive/Toeplitz/ToeplitzWindow.lean) 的充分常数，允许双侧无限尾。所有量都是条件数学对象。未用手机图像估计它们。

## 1　有限方阵的逆界

用单位圆上的均匀概率测度。令 $T_{n,d}(a)$ 的第 $i,j$ 项为 $\int a(w)w^{j-i}$，指标从零起。设

$$
0<\alpha\le |a|\le M,\quad \operatorname{Lip}a\le A,\quad
a=|a|e^{i\theta},\quad |\theta|\le B,\quad \operatorname{Lip}\theta\le L .
$$

这里使用弦距离和单值实相位。取非负整数 $m,n$，定义

$$
2^m\ge64L^2,\quad T=B(m+1),\quad n\ge24T^2+1,\quad N=n2^m,\quad
H=4e^{2T}/\alpha,\quad J=(1+HM)N+HA .
$$

若 $d>N,\ d\ge\max(\pi,4\pi J)$，[方阵定理](Passive/Toeplitz/ToeplitzInverse.lean)给出 $\|T_{d,d}(a)^{-1}\|\le D=4H$。小窗口不能无条件纳入。例如在单位圆取 $(1-\frac23w^{-1})(1+\frac34w)^2$。每个因子都落在右半平面，有光滑实相位，相乘后的常数项却为零，故一阶截窗奇异。这个例子只检验符号命题。

**相位乘子。** 写 $D_q=1+\cdots+w^{q-1}$。从 $P_0=1$ 递推
$$
P_{j+1}=P_j+w D_{2^j}^2/2^j .
$$
在圆周上，[增量的绝对值](Passive/Toeplitz/ToeplitzFejer.lean)等于 $\Re P_j=|D_{2^j}|^2/2^j$，其积分为 1。于是 $\int |P_m|\le m+1$。令 $Q(z)=\int\theta(w)P_m(z\bar w)$。[实部的逼近误差](Passive/Toeplitz/ToeplitzLift.lean)至多 $1/4$，且 $|Q|\le T$。对 $p=(1+iQ/n)^n$，[相对误差估计](Passive/Toeplitz/ToeplitzPower.lean)给出[扇形下界](Passive/Toeplitz/ToeplitzSector.lean)
$$
\deg p\le N,\qquad |p|\le e^T,\qquad \Re(a\bar p)\ge\alpha e^{-T}/4.
$$
固定 $B$ 时，按最小允许值选 $m,n$，$N,H$ 对 $1+L+\alpha^{-1}$ 仅需多项式代价。此处使用了有界相位，单有局部相位变化率不能直接套用这个常数。

**两端。** 将向量写成 $X(w)=\sum x_jw^j$。若最后 $N$ 项为零，$pX$ 仍在窗口中。用它作[测试向量](Passive/Toeplitz/ToeplitzTest.lean)，由 [Parseval 与配对](Passive/Toeplitz/ToeplitzForm.lean) 得 $\|x\|\le H\|T_{d,d}(a)x\|$。若最前 $N$ 项为零，对负相位构造乘子，再[反序取共轭](Passive/Toeplitz/ToeplitzEnds.lean)得到相同常数。

**拼接。** 写 $\omega=e^{i\pi/d}$，$U_j=\operatorname{diag}(1,\omega,\ldots,\omega^{j-1})$，$\rho=|\omega-1|\le2\pi/d$。[旋转积分](Passive/Toeplitz/ToeplitzSpin.lean)与[符号差的范数界](Passive/Toeplitz/ToeplitzBound.lean)给出
$$
\|T_{j,d}(a)U_d-U_jT_{j,d}(a)\|\le A\rho .
$$
把 $x+U_dx$ 的末 $N$ 项、$x-U_dx$ 的首 $N$ 项分别置零，每次[丢掉的范数](Passive/Toeplitz/ToeplitzClip.lean)至多 $N\rho\|x\|$。两次应用上段，各得 $\|x\pm U_dx\|\le2H\|T_{d,d}(a)x\|+J\rho\|x\|$。求和并用 $J\rho\le1/2$ 即得所述方阵定理。

## 2　矩形观测的额外一行

令 $a=f-zg$，$K=T_{d+1,d}(a)$，$\|g\|_\infty\le M$。在不同区域对不同符号要求第 1 节条件，统一使用同一个预算。

- 内域对 $\bar w a$ 使用逆界。它的方阵正好是 $K$ 去掉首行。[解剩余各行](Passive/Toeplitz/ToeplitzPencil.lean)后，首行差值给出 $y=b e_0+Kx$，$|b|,\|T_{d+1,d}(g)x\|\le C\|y\|$，其中 $C=1+MD$。
- 外域对 $a$ 使用逆界。令 $T_{d,d}(a)x=e_0$，$y=-(x+U_dx)/2$。由于 $\omega^d=-1$，即便 $Kx$ 的最后一项很大，也有 $(I+U_{d+1})Kx=2e_0$。故[外域残差](Passive/Toeplitz/ToeplitzOuter.lean)满足
$$
2(e_0+Ky)=-(KU_d-U_{d+1}K)x,\quad
\|e_0+Ky\|\le A\pi D/d,\quad
\|T_{d+1,d}(g)y\|\le MD .
$$

因此只要
$$
d\ge \pi+N+1+4\pi J+4(k+1)e C A\pi D ,
$$
[射线外推](ray.md)要求的残差吸收即成立。[Budget.window](Passive/Toeplitz/ToeplitzWindow.lean) 在给定内外符号条件、几何和坐标的前提下，已从这里接到[式 (44) 的有限双边界](fold-nodes.md)。这一命题不要求相位乘子是真实 OLED 的透射率，亦未把所有星形域条件内置为假设的自动推论。

[独立复算](verify_toeplitz.py)用 $g_j=3^{-|j|}, f_j=g_{j-1}$ 检查 30 组方程和残差。它只检查代数及数值实现。有限截面的稳定性已有系统研究，带状情形可参阅 [Böttcher 与 Grudsky 第 3 章](https://epubs.siam.org/doi/10.1137/1.9780898717853.ch3)。这里未判定上述定量常数或论证的优先权。

## 3　径向几何到窗口条件

[ToeplitzRadial](Passive/Toeplitz/ToeplitzRadial.lean) 形式化了剩余的几何连接。Gauge 的 Lipschitz 径向函数给出内缩域的开性、闭包界、外推节点及节点距离下界。Chart 的仿射圆盘缩放把物理节点送入同一条实轴，并保留圆盘解析坐标的全纯性。Buffer 选择
\[
\tau_k=c(k+1)^{-3}
\]
后，所有外推点自动落在外域的径向带内，内缩坐标满足 RayWindow 的双曲长度条件。`Pair.finite_window` 将这些证书代入 `Budget.window`，因此在明确给出的符号、径向 Gauge、坐标和 `Left` 归一化条件下，直接得到式 (44) 的有限双边界。

这里的 Gauge、Chart、Buffer 与相位条件仍是建模条件。它们没有被解释为 Axon 20 的已验收物理参数，也没有把残差自动归因于 OLED 结构。

## 4　Gauge 自由度与可辨识性

[Gauge 可辨识性定理](Passive/Toeplitz/ToeplitzGaugeIdent.lean) 区分了径向函数和证明预算。完整归一化单位边界在正齐次律下唯一确定径向函数。Lipschitz 常数与包围半径可以同步放大而不改变任何径向子水平集，因此不能从边界或窗口指数中反推为 OLED 的制造参数。

这给共同观测关系增加了一个必要的等价类检查。只有由 `c=Phi(theta)+epsilon_c` 与 `y=A_theta x+epsilon_y` 共同约束到完整归一化边界时，才能讨论 Gauge 本身的物理识别。有限波长峰、局部格点或单一显示状态只产生部分边界条件。

## 5　有限观测的不可辨识性

[有限 Gauge 碰撞定理](Passive/Toeplitz/ToeplitzGaugeFinite.lean) 将有限波长和有限峰值写成有限点值观测。任何在观测点消失、在未观测方向非零的正齐次 Lipschitz 扰动都会生成相同观测的不同 Gauge。于是有限数据上的唯一重建器不存在，除非引入额外物理约束来排除该扰动类。

对于归一化后落在同一实轴的有限峰值，`realAxisPerturbation` 取 `q(z)=|Im z|`，给出无需额外构造假设的显式碰撞族。

## 6　任意有限峰值方向

`ToeplitzGaugeDirections.lean` 将实轴特例推广到任意有限个非零复方向。给定 `s_i`，令

$$
\ell_i(z)=\operatorname{Im}(\overline{s_i}z),\qquad
q_s(z)=\min_i\frac{|\ell_i(z)|}{\lVert s_i\rVert}.
$$

每个 `ell_i` 是把复平面视为实二维空间后的线性泛函，归一化绝对值是 1-Lipschitz。有限最小值仍然是 1-Lipschitz、非负并满足非负实缩放律。它在全部观测方向 `s_i` 上消失。形式化证明用 `Module.Dual.exists_forall_ne_zero_of_forall_exists` 选择见证点。因为每个 `ell_i` 的核是真子空间，有限核的并集不能覆盖整个实二维空间，见证点可以同时避开所有核。

于是 `arbitrary_direction_collision` 在 `n>0` 且每个 `s_i≠0` 时，直接实例化 `finite_observation_collision`，产生相同有限峰值观测而径向函数不同的两个 Gauge。该结果说明“峰值方向一般分散”本身不能消除径向 Gauge，自由度的消失必须来自额外的连续边界观测、物理参数族限制或其它独立约束。这里的 `s_i` 与 Gauge 是数学对象，仍不等同于已验收的 OLED 微观结构或完整 PSF。

## 7　零方向、重复方向与相干交叉项

`ToeplitzGaugeCoherent.lean` 将有限索引推广为任意有限型 `ι`。零方向不再进入归一化距离的分母，而是通过 `lineValue a 0=0` 直接消去。重复方向只重复同一条核，因此不会产生新的独立约束。若方向族全部为零，形式化结果改用 `q(z)=‖z‖`，仍得到有限观测碰撞。

含交叉项的观测写成

$$
C_i(G)=\left\lVert u_i\,\rho_G(s_i)+v_i\right\rVert^2 .
$$

固定的 `u_i,v_i` 表示两条相干路径的复振幅。这个平方展开含有交叉项

$$
2\operatorname{Re}(\overline{u_i}v_i)\rho_G(s_i).
$$

`coherentPerturb_obs` 直接证明 Gauge 扰动在观测方向消失时，平方项与交叉项同时保持不变。`coherent_finite_collision` 因而推广有限观测不可辨识性到含零方向、重复方向和固定相干交叉项的模型。结论的物理边界保持不变，`u_i,v_i` 是条件性观测系数，并非当前 OLED 装置已经辨识出的传播参数。
