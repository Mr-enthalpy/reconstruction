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
