# AI4Math 研究续接

**2026-12-17 · 研究续接。** 首批 15 篇条件数学研究及复算代码保存在 [Meta 仓 2909d47 的研究索引](https://github.com/Mr-enthalpy/Using-the-diffraction-defects-of-under-display-cameras/blob/2909d476634da175efbae9613a99123bd65a95d2/README.md#conditional-inverse-problems-2026-12-17)。从[空间颜色归属与共享标定原点](https://github.com/Mr-enthalpy/Using-the-diffraction-defects-of-under-display-cameras/blob/2909d476634da175efbae9613a99123bd65a95d2/docs/research/2026-12-17-color-boundary.md)可直接查阅最新定理与有限窗口证书。适用条件见各篇正文，系统 B 的实验验收以[光学证据](../docs/evidence.md)为准。

## 固定读数的维数与共享未知量

2026-12-17 · [一般结论与可复算反例](shared-readouts/README.md)给出标量目标在 $m$ 个凸分支上的尖锐通用上限 $m^2$，并区分固定投影与同一帧内的自适应查询。[连续原点定理](shared-readouts/translation.md)证明了第十五篇模型的一条、两条、三条读数分界。固定空带半宽、剩余间隙为有效次数的负二次幂时，三条足够且必要。临界指数等号处的过渡函数仍未知。可复核第二部分 §4 的二维外推下界与 §5 的第三条选择读数。

同日 · [矩阵束的多行消元判据](shared-readouts/pencil.md)将用户评审的两读数模型推广到任意固定维数。[有损压缩与法向曲线](shared-readouts/width.md)给出单法向模型的双向风险界，构造非负的严格碰撞，并证明短、长阵列下不同的误差指数。两个极限之间的指数仍未求出，可用该文 §3 的系数界和 §4 的 Gram 残差界夹逼。两份独立的复算脚本随正文保存。

旧 LCD 工作保留在[历史支线](../docs/legacy.md)。本分支未引入新的实测数据或设备实验。

接手者先读[架构](../docs/architecture.md)和[系统 B 证据](../docs/evidence.md)。收到启动任务后使用[自主研究指令](../docs/launch.md)。从真实观测关系自主选择和重述问题，直接推进推导、证明、构造或反例。无需等待鬼影唯一分离、装机或完整标定。缺少 RAW 时可在明确的条件下做数学，不得声称完成数据验证。

## 研究材料如何组织

有实质工作的分支在本目录下以问题命名，首篇记录交代对象、依据、进展和最强反例，可参考[记录格式](record.md)。证明、反例输入、最小复现程序与必要测试放在同一问题目录。跨问题反复使用且有明确契约的方法再提取为共享代码。大数组、搜索日志与私有路径放在忽略目录 `outputs/ai4math/`。无需为未开展的方向建目录。

每次交接在本页更新最近可核查结果、尚未解决的具体障碍、下一步可验证动作和对应记录。失败分支保留适用域和反例。单纯列举方向、运行次数或漂亮图表不计为结论。
