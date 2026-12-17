# AI4Math 研究续接

**2026-12-17 · 研究续接。** 首批 15 篇条件数学研究及复算代码保存在 [Meta 仓 2909d47 的研究索引](https://github.com/Mr-enthalpy/Using-the-diffraction-defects-of-under-display-cameras/blob/2909d476634da175efbae9613a99123bd65a95d2/README.md#conditional-inverse-problems-2026-12-17)。从[空间颜色归属与共享标定原点](https://github.com/Mr-enthalpy/Using-the-diffraction-defects-of-under-display-cameras/blob/2909d476634da175efbae9613a99123bd65a95d2/docs/research/2026-12-17-color-boundary.md)可直接查阅最新定理与有限窗口证书。适用条件见各篇正文，系统 B 的实验验收以[光学证据](../docs/evidence.md)为准。

本页只记录本仓的数学进展。旧 LCD 工作保留在[历史支线](../docs/legacy.md)。本分支未引入新的实测数据或重建实现。

接手者先读[架构](../docs/architecture.md)和[系统 B 证据](../docs/evidence.md)。收到启动任务后使用[自主研究指令](../docs/launch.md)。从真实观测关系自主选择和重述问题，直接推进推导、证明、构造或反例。无需等待鬼影唯一分离、装机或完整标定。缺少 RAW 时可在明确的条件下做数学，不得声称完成数据验证。

## 研究材料如何组织

有实质工作的分支在本目录下以问题命名，首篇记录交代对象、依据、进展和最强反例，可参考[记录格式](record.md)。证明、反例输入、最小复现程序与必要测试放在同一问题目录。跨问题反复使用且有明确契约的方法再提取为共享代码。大数组、搜索日志与私有路径放在忽略目录 `outputs/ai4math/`。无需为未开展的方向建目录。

每次交接在本页更新最近可核查结果、尚未解决的具体障碍、下一步可验证动作和对应记录。失败分支保留适用域和反例。单纯列举方向、运行次数或漂亮图表不计为结论。
