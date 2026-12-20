# 径向 Gauge 与物理结构的可辨识性

本篇只讨论从共享观测结构中抽出的数学 Gauge。它不是 Axon 20 的已验收 OLED 参数，也不把系统 B 的有限测量提升为完整结构辨识。

## 两个相反方向

`Passive/Toeplitz/ToeplitzGaugeIdent.lean` 形式化了两条结论。

- 若两个 Gauge 都满足正齐次性、正性和有界包络，并且它们在所有非零方向上的单位边界完全相同，那么 `rho_eq_of_boundary` 证明两个径向函数逐点相等。精确的完整边界加上归一化齐次律，足以识别径向函数。
- Lipschitz 常数 `P` 与包围半径 `R` 不是同一个可辨识对象。`loosen` 可以任意增大它们而保持同一个 `rho`。`loosen_same_region` 证明所有径向子水平集不变，`certificates_not_identifiable` 证明函数本身不变。这些量是稳定性证明的预算，不应解释为 OLED 的物理尺寸或制造参数。

## 对 OLED 共享观测的含义

物理结构应先通过 `theta -> A_theta` 或 `theta -> Phi(theta)` 进入可观测算子。只有当实验约束能够确定完整的归一化径向边界时，Gauge 的第一条定理才允许把该数学对象当作可辨识的中间表示。单色峰位置、局部强弱格点或有限节点约束只给出边界的部分条件，不能直接触发该定理。

因此当前证据允许保留 Gauge 等价类和算子不确定性。它没有证明 `A_theta` 的唯一物理参数，也没有把标定残差自动分配给 OLED、标定管线或场景重建。

## 有限波长与有限峰值

`ToeplitzGaugeFinite.lean` 把有限观测写成
\[
\operatorname{Obs}_s(G)_i=\rho_G(s_i),\qquad i\in\operatorname{Fin}(n).
\]
若存在一个非负、Lipschitz、正齐次的扰动函数 `q`，它在全部有限观测点 `s_i` 消失，却在某个未观测点为正，那么 `perturb` 生成的第二个 Gauge 与原 Gauge 在全部有限峰值上完全相同，同时径向函数不同。`no_finite_reconstructor` 进一步证明，任何只接收这组有限实数观测的重建器，不可能对这两个 Gauge 同时正确。

这一定理是有限波长和有限峰值数据的严格不可辨识性结果。它不依赖噪声、优化器或具体正则化。对 OLED 系统而言，有限单色波长和有限衍射峰值只能约束观测算子的有限投影，除非额外的物理结构假设排除了这种 `q` 扰动，否则不能唯一恢复完整径向 Gauge，更不能直接唯一恢复微观制造结构。

`realAxisPerturbation` 给出一个无额外存在性假设的具体实例。若有限峰值在归一化坐标中落在同一实轴上，`q(z)=|Im z|` 在所有观测点为零，在 `I` 处为正，因此任意正扰动幅度都产生一对完全相同有限观测的不同 Gauge。

## 任意有限方向族

`ToeplitzGaugeDirections.lean` 去除了“所有峰值落在一条实轴上”的几何限制。设有限观测方向为非零复数 `s_i`。对每个方向定义实线性泛函

\[
  \ell_i(z)=\operatorname{Im}(\overline{s_i}z),\qquad
  q_s(z)=\min_i\frac{|\ell_i(z)|}{\lVert s_i\rVert}.
\]

`lineValue_lip` 证明每个归一化距离函数是 1-Lipschitz，`directionalQ_lip` 则证明有限下确界仍是 1-Lipschitz。它在每个 `s_i` 上为零，并且对非负实数满足正齐次律。关键见证由 `Module.Dual.exists_forall_ne_zero_of_forall_exists` 给出：每个 `ell_i` 的核是真子空间，有限个这样的核不能覆盖复平面，所以存在一个 `z` 同时避开全部核，因而 `q_s(z)>0`。

由此 `arbitrary_direction_collision` 对任意非空有限非零方向族给出完全相同的有限 `Obs`、不同的径向函数。结论保留了真正的条件边界：它作用于径向 Gauge 类，而不是声称任意有限物理测量都能被该 Gauge 完整表示，也没有把非零方向假设解释成 Axon 20 已验收的峰值模型。

## 零方向、重复方向与相干交叉项

`ToeplitzGaugeCoherent.lean` 把有限指标从 `Fin n` 推广到任意有限型 `ι`。给定方向族 `s : ι → ℂ`，构造只在非零方向子类型上取最小值的 `coherentQ`。零方向由 `lineValue a 0 = 0` 单独处理，重复方向只是同一个核的重复出现，不会增加约束。若所有方向都为零，则使用 `q(z)=‖z‖`，因此结果覆盖含零方向的完整有限族。

相干观测定义为

\[
  C_i(G)=\lVert u_i\,\rho_G(s_i)+v_i\rVert^2,
\]

其中 `u_i` 与 `v_i` 是固定复振幅。展开后包含两条路径的平方项和交叉项 `2 Re(conj(u_i) v_i) rho_G(s_i)`。`coherentPerturb_obs` 证明只要 Gauge 扰动在全部有限方向上消失，交叉项也完全不变。`coherent_finite_collision` 因而给出含零方向、重复方向和固定相干交叉项的有限观测不可辨识性定理。

这仍是一个条件性物理抽象。它证明交叉项本身不会自动消除有限 Gauge 自由度，但没有假定 Axon 20 的全部相干场、传播相位或强度系数已经由现有测量辨识。
