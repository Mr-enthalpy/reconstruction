# 历史支线 · 系统 A

旧工程完整保留在[历史分支 `codex/legacy-lcd-d2-d6`](https://github.com/Mr-enthalpy/reconstruction/tree/codex/legacy-lcd-d2-d6)，基线为 [42c2302](https://github.com/Mr-enthalpy/reconstruction/tree/42c2302a16deb1d8e1177f90fde474abc9c091b5)。分支创建时与本地 main 同树，比 Meta 已固定的 ef07c1b 多 24 个提交。恢复 Meta 指针只能得到当时的快照。这里没有更新指针。

只读查阅可在本仓执行 `git show 42c2302:README.md` 和 `git show 42c2302:AGENTS.md`。旧代码、依赖与复现方式都按该版本读取，包括 src/lcd_reconstruction、experiments、tests、handoffs、pyproject.toml。旧本机环境与忽略的 outputs 留在原地，不能据此认定新分支依赖这些包。

| 入口 | 保留结论 |
|---|---|
| [D2 至 D6.1 报告](https://github.com/Mr-enthalpy/reconstruction/tree/42c2302a16deb1d8e1177f90fde474abc9c091b5/docs/reports) | 系统 A 使用独立 LCD 和工业相机。冻结 21 波段核不代入系统 B，也不使用 B 的候选模型替换旧协议 |
| [D5.4 科学判决](https://github.com/Mr-enthalpy/reconstruction/blob/42c2302a16deb1d8e1177f90fde474abc9c091b5/docs/reports/2026-10-30-d5.4/scientific_decision.md) | 在指定先验与估计器下，已知模板可检测并不保证反演成功。0.1% 和 0.5% 噪声下受限逆均为 0/27 组通过。结论限于该协议 |
| [D6 与 G4](https://github.com/Mr-enthalpy/reconstruction/blob/42c2302a16deb1d8e1177f90fde474abc9c091b5/docs/reports/2026-11-01-d6/README.md) | 保留 A6。14 个留出场景一次性评估已经完成，禁止重开选模。报告说明原摘要序列化失败及恢复记录 |
| [D6.1](https://github.com/Mr-enthalpy/reconstruction/blob/42c2302a16deb1d8e1177f90fde474abc9c091b5/docs/reports/2026-11-02-d6.1-downstream/README.md) | 保留分组、来源偏差和下游独立性约束。模拟标量代理不能充作拜耳测量 |

本分支允许讨论旧例揭示的逻辑区别。其数值、光路、噪声和可辨识性结论都不能作为 Axon 20 的测量依据。
