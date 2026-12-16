# 系统 B 数据与结论索引

证据快照为 [optic_system ece93e5](https://github.com/Mr-enthalpy/optic_system/tree/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38)。本地光学仓若处于更早的 Meta 固定版本，可直接读下方固定链接。最新实验进度只看[光学续接页](https://github.com/Mr-enthalpy/optic_system/blob/udc-main/docs/psf-current-state.md)与[路线图](https://github.com/Mr-enthalpy/optic_system/blob/udc-main/docs/roadmap.md)。

## 先确认哪些证据可用

系统 B 为 Axon 20 自身黑屏显示层与前摄。早期 A/B/C 是手机姿态，均属于系统 B。后期单动作 A/B/C 分别代表保持、插拔、调谐。两者也与历史 LCD 装置 A 无关。单手机、单场点、特定装置下的点源结果不能直接外推到全视场。见[装置登记](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-11-30-apparatus-register.md)和[物理模型约定](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-11-30-psf-model-contract.md)。

| 证据与原报告 | 可用于推理的边界 |
|---|---|
| [12 月 1 日观测分解](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-psf-component-stage-report.md) · [12 月 2 日辨识边界](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-02-psf-component-stage-report.md) | 450/500/550/600/650 nm 为单色仪设定。中央强峰、二维阵列有观测支持。归一化几何近似保持，强度图不能仅靠波长缩放统一。早期资料未测线宽，无绝对辐射定标 |
| [格点](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-lattice-exploration.md) · [弱类](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-finer-grid-result.md) · [I1](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-i1-offline-result.md) | B550 细格候选 (4.762,−0.028)、(0,6.548) 为 acquired px。五波段重复预测 SSE 比 0.710–0.828 支持弱结构。最小原胞、双基元幅相、独立能量均未定 |
| [鬼影](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-ghost-return-model.md) · [峰翼](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-supported-halo-wings.md) | 次级像反向斜率约 −1.001 至 −1.003。源端与内部反射未分清。A 姿态不能当作已扣鬼影。峰翼、缓变背景及方向剩余可混淆，误差改善不等于能量占比 |
| [I2 源平均](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-i2-robustness-result.md) · [条件敏感性](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-01-i2-nuisance-result.md) · [截断与近抵消](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-02-i2-coverage-stability-result.md) | 裁剪内的外围格点仍有实测约束。C600 近抵消的极端尺度约 1.87×10¹⁵，需区分截断、优化和浮点抵消。稳定计算不给出真实通光 |
| [B01–B10](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-11-e1-b01-b10-paired-analysis.md) · [同色复核](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-11-anchor-lattice-flux-residual.md) | 旧夹架 B01–06 与 B07–10 分属两个几何状态。不可当成连续同姿态波长扫描 |
| [新架时间对照](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-13-plate-550-review.md) · [X03](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-14-x03-position-review.md) · [单动作复核](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-15-plate-actions-review.md) | 550 nm 短时稳定有条件。X03 以 y 为主，M02R 以 x 为主且随像近环下降约 19%。保留失败事实，不把所有变化归到 UDC |

T1 峰位、T2 级次能量和 T3 完整 PSF 预测独立验收，当前均未通过。候选模型输出须标明模拟或预测。后期分束参考不能追溯校正早期数据。

## 私有数据定位

用 `AXON20` 表示开发机数据根，用 `OPTICS` 表示光学仓根。本机映射见本工作区忽略文件 `outputs/ai4math/local-paths.md`。新克隆需使用数据持有者给出的根目录。下表均为只读来源。此次核对目录和报告，未重新验算数据。

| 相对 AXON20 的位置 | 读取原则 |
|---|---|
| `ghost_series_20261130_A01/` | 从 `protocol.json`、`campaign_completion_receipt_20261201.json`、`geometry_config.json` 追到 `captures/<采集名>/plan.json` 和 `batch_*`。首尾暗场在 captures 的 dark_start、dark_end 前缀目录。相同前缀有多次尝试，按收据确认，不用目录顺序，排除 preview |
| `C600_retake_20261201_02/` | 查 `admission.json`、`captures/` 和 `dark_current_01/`。补拍使用匹配当前暗场，保留原始 C600 区别。见[迁移记录](https://github.com/Mr-enthalpy/optic_system/blob/ece93e53bd5ccc8c8a1bab42bf47bc9c6793de38/docs/reports/2026-12-02-abc-data-migration.md) |
| `development/E1_DENSE_V2_20261211_01/` | 仅 B01–B10 已公开分析的开发计划 0000–0037。逐块区分暗场、锚点与其他波长 |
| `development/E1_PLATE_550_02/`、`development/E1_PLATE_CROSS_03/` | 新架时间基线与 X01–X03。旧重启会话不混用 |
| `development/E1_PLATE_ACTIONS_01/`、`development/E1_PLATE_ACTIONS_02/` | 分读 `qc-24.json` 和 `qc-04.json`、各自的 `frozen-center.json`、`gravity/`。M02 时序失败、M02R 通量失败均保留 |

新式 E1 计划目录先查 `verified-plan-audit.json`、`gravity-link.json`（有见证时）、`run_*/archive-payload.tar` 和 `reference/<UUID>/reference.json`、`spectrum.csv`。复用分析口径前核对哈希、实际曝光、传感器时间、裁剪原点及奇偶相位、饱和掩膜和暗场配对。按原报告选择帧，不能对所有批次统一去首帧。参考谱与手机有时间差。保留波段不读取、不用于任何选择。

## 可直接查阅的派生证据

以下前缀为 `OPTICS/outputs/ghost_resume_20261130/`。保留各目录的说明、索引及条件标记，不把拟合快照当作独立观测。

- `geometry_inputs/manifest.json` 与 `geometry_inputs/native_crops.npz` 为早期原生裁剪入口。补拍暗场另查 `C600_current_dark_inputs/dark_crops.npz` 及同目录清单。
- `finer_grid_01/`、`ghost_return_01/`、`supported_halo_03/` 分别对应细格、回程与峰翼探索。
- `i1_two_motif_02/`、`i2_robustness_01/` 有分姿态、波长与相位的 NPZ。外域审计查 `coverage_20261202/results.json`，病态条件查 `i2_stability_20261202/summary.json` 和 `results.json`。
- 后期七对复核另在 `OPTICS/outputs/actions_review/`，包括 `timeline.png`。开发期私有脚本不作为本仓库依赖。
