# 搜索器复现

**K₆₆ 正例**　从仓库根目录运行 python -B check_solution.py 即可完整复核。若只取一份脚本，[k34_rebuild.py](k34_rebuild.py) 无输入即可重建并全检。[商目录与拼合](../notes/groups64.md)列出成功搜索、断点和小阶回归的命令。[第二轮评估](../notes/round2.md)记录其他试验。下文主要为第一轮的代码。

所有命令从项目根目录执行。需要 Python 3.10+ 和支持 Rust 2021 的工具链。本次使用 Windows x86-64、Python 3.14、Rust 1.94.0，均只用标准库。分解文件由独立的 [Python 验证器](../verify_k66.py) 复查。算法依据见 [分析](../notes/k66_analysis.md)。

## 一条命令跑回归或开启新实验

```powershell
python -B search/run.py --test
python -B search/run.py --no-build --jobs 5 --seconds 600
python -B search/run.py --no-build --jobs 5 --seconds 600
```

第一行在 `runs/replay/bin` 构建 13 个 Rust 程序并运行各项回归，包含 Python 校验器和编码器测试，并搜索 K₁₆ 正例。第二行启动 600 秒实验，第三行基于原目录的断点追加 600 秒。可用 `--out` 换新目录。同一目录只能开一个调度器。分片、随机种子、程序版本变更时请用新目录。阈值和计时以完整批次为界，可能稍晚退出。Lean 的实际内核复核另见 [Lean 说明](../lean/README.md)。

并发数按顺序启用以下队列。1 个进程轮流跑两个标准配对分片。2 个进程分别跑这两个分片。第 3 个跑偶 starter 的仿射消元。第 4 个先找乘子受限最优见证，再按代表检查 8 轨道族和恰好 7 轨道族。第 5 个做开放固定点块的模拟退火。第 6、7 个分别做指数 5、13 的分层搜索。第 8 个跑广义四元数群的提升排除。资源紧张时可仅单独运行下方某一程序。调度器用于新实验，本次原始长跑是手动分阶段启动的。

## 单独运行

下列程序编译后缀按 Windows 书写。程序从前缀对应的状态文件恢复，偶 starter 还需要 `--resume`。使用每个任务独占的前缀，文件后缀由程序添加。时间参数为绝对 Unix 秒。除了 `pattern` 的 0 表示无截止时间、`quotient` 的 all 表示小阶穷举，其余命令需要正的未来时间。

```powershell
$until = [DateTimeOffset]::Now.AddMinutes(10).ToUnixTimeSeconds()
$bin = "runs/replay/bin"
& "$bin/pattern.exe" 65 11 0 1 runs/new11 0
& "$bin/orbits.exe" core 6601 runs/newcore $until
& "$bin/orbits.exe" count runs/newexact 0
& "$bin/orbits.exe" exact runs/newexact $until
& "$bin/orbits.exe" break 6633 runs/newsample $until
& "$bin/quotient.exe" 15 5 7 31 runs/new16 all
& "$bin/quotient.exe" 65 13 31 6413 runs/new13 $until
& "$bin/walk.exe" 65 668 runs/newwalk $until results/k66_orbit16.mates.txt
& "$bin/even.exe" --prefix runs/neweven --seed 663 --until $until
python -B verify_k66.py --order 16 runs/new16.best.json --summary
python -B verify_k66.py results/k66_orbit16.json --summary
```

这些命令演示各个入口。连续执行耗时命令前应重新计算 `$until`。验证器退出码 0 表示完整 P1F，1 表示有效分解但未满分，2 表示输入不合格。循环构造中的 q 是有限点个数，目标图有 q+1 点。

| 程序 | 输入和输出 | 计数口径 |
|---|---|---|
| pattern | q、恰换 k 对、从 0 起的分片号、分片数、前缀、截止。支持 q 为 3 至 65 的奇数。按支撑集组合序号取模分片。 | `.state` 为 q、k、分片号、分片数、下个掩码、下个序号、递归结点、最佳、分片支撑数、满足必要条件数、规范代表数、33 桶分数直方图。下个掩码达到 $2^{\lfloor q/2\rfloor}$ 即该片完成。 |
| orbits | core 和 break 依次给种子、前缀、截止。固定 q=65。core 到 30 个好位移且两个 60 圈即停。break 抽样 8 轨道族。exact 按序无截断检查该族，count 用动态规划独立计数。 | `.state` 前七项为是否 core、随机状态、批次、结点、评分次数、最佳好位移数、次目标，随后为直方图。`.exact` 第一项改为代表总数，批次为已完成代表。抽样和穷举有重叠。 |
| quotient | q、加法指数、要求的最少好位移数、种子、前缀、截止。小阶 all 不重启。 | `.state` 为 q、指数、阈值、随机状态、批次、结点、提前闭圈剪枝数、达标叶、最佳、最深非叶层、是否 all。阈值 31 时未达标的近解不会输出。 |
| walk | q、种子、前缀、截止、初始配偶序列或 pattern。 | `.state` 前八项为 q、随机状态、评分次数、步数、重启数、最佳、次目标、当前目标加一，再接直方图和三个配偶表。每 1024 步重热，计数允许重复。很小的阶可能没有可行短交换。 |
| even | 见 [双极点参数与测试](../notes/even.md)。 | `.json` 为完整因子表，其余程序用 `.best.json`。 |

所有分数直方图均从 0 桶开始。随机状态写盘后可从相同批次边界续跑。程序先写临时文件再重命名。候选和状态分开写出，异常中断时以状态文件的完整批次为准，候选一律重新校验。新程序请勿接续旧版本的不兼容文件。

## 本次运行的对照信息

* `p07` 到 `p10` 单片，`p11-a/b` 起两片。Rust 直接编译 `rustc --edition=2021 -O search/pattern.rs -o runs/pattern.exe`。
* `orbit16` 使用 core 种子 6601。另以 break 6633 做抽样，`defect2` 做 exact。core 和 break 在加入 exact 模式前已启动，其抽样逻辑未变。编译时对部分长跑使用 `-C target-cpu=native`，这只影响 Rust 搜索速度。Lean 证明全部使用内核。
* `even0` 种子 663，`walk_open` 种子 668，后者起点为 [固定见证的配偶向量](../results/k66_orbit16.mates.txt)，位置 1 至 64 各记一个配偶。分层搜索种子为 6400 加指数，要求至少 31 个好位移。
* [定时快照脚本](monitor.py) 读取这次的特定前缀和 `runs/timing.json`，每 30 分钟更新 [快照](../notes/checkpoints.md)。新实验的状态直接读各自输出目录。

## 后续补充的搜索方向

* `rustc --edition=2021 -O search/seven.rs -o runs/seven.exe`，再执行 `runs/seven.exe 0 2 runs/fresh7a $until` 和 `runs/seven.exe 1 2 runs/fresh7b $until`。两分片可并行。此处只寻找满分，无需计算每个失败者的总分。状态依次为分片号、分片数、全部支撑任务数、该片完成任务数、规范余块数、未触发提前闭圈的余块数、非空任务中枚举的主体数、候选测试数、递归结点数、最长连续通过的测试前缀。每个任务含多个余块，复用主体枚举。该前缀的顺序为 13、26、其余非单位差、单位差。`.prefix.json` 保存前缀纪录，内含的总分经另一次完整复核，不能视作全部候选的最高得分。
* [仿射消元](../notes/lift_rank.md) 给出了双极点路线的判据、复核证书与计时对照。常规调度器使用这种方式查找满分候选，保留 Gray 码版本用于计算近解得分或交叉验证。
* `awake_windows.py` 是本次长跑的独立限时保活辅助程序，只读取 `runs/timing.json` 的结束时刻。它向系统申请当前进程运行期间保持唤醒，不写电源配置。通用调度器不启动它。

## 对固定近解的定半径修补

`pattern` 的末尾加参数 `repair` 时，中心改为 [乘子 16 见证](../results/k66_orbit16.json)，要求 q=65。命令如 `runs/replay/bin/pattern.exe 65 8 0 1 runs/repair_example 0 repair`。断点后缀变为 `.repair`，计数含义不变。支撑掩码现在按差 1 到 32 编号，唯一可用的去重作用是已验证保持中心的乘子群。差 13 和 26 对应原固定块内的两条有限边，不动它们则小圈无法打开。

[支撑计数器](support_counts.py) 独立于 Rust。对每个单位诱导的置换求不相交循环，每个循环整体选入或不选。按支撑大小与已触及的必要类做动态规划，再用 Burnside 平均固定子集数。结果与搜索器的支撑数核对。可执行 `python -B search/support_counts.py`。

## 保留边与小圈剪枝

把 `repair` 换成 `repair-filtered`，或在普通标准配对模式附加 `filtered`。断点后缀与模式名相同。对潜在新边 $xy$ 与任一非零位移 $d$，从 $x$ 出发按 $F_d,F_0,F_d,\ldots,F_d$ 沿中心分解走，预先存储到达 $y$ 的长度 1、3、5、7、9、11 的路径对应的原边编号集合。无穷点边恒保留。若其中一组编号与替换支撑不交，该路径在新分解中仍存在。此时加入 $xy$ 将闭合小于全阶的圈，所以从候选表删去这行。对较小阶只预存严格短于生成圈的情形。此法只保留 P1F 判定，未通过的候选分数分布会改变。K₆₆ 的见证搜索命令例如

```powershell
$until = [DateTimeOffset]::Now.AddMinutes(15).ToUnixTimeSeconds()
runs/replay/bin/pattern.exe 65 12 0 1 runs/local12 $until repair-filtered
```

## 其他受限搜索

* `runs/replay/bin/pattern.exe 65 10 0 1 runs/t28_example 0 translation-filtered` 使用 [28 位移见证](../results/k66_translation28.json)，按差标记删除边。需要同时击中原分解的九个未生成圈，且应用保留边与小圈剪枝。断点后缀为 `.translation-filtered`。
* [四元数群的投影和提升](../notes/quaternion.md) 使用 `runs/replay/bin/quaternion.exe 660904 runs/quaternion_new $until 0`。设末尾的路径上限为 10 并将截止时间设成 0 即可复核短跑。
* [五顶点任意改色](../notes/interface5.md) 使用 `runs/replay/bin/interface5.exe runs/five_new $until`。保持其余 61 个点之间的每条边所属的因子不变。

## 标准配对的轻类和镜像去重

可在标准配对命令后加 `light` 或 `light-reverse`。对于真因子 p，把模 p 非零正负类中仅选一对原边的类称为轻类。沿保留匹配有从每个轻端点到其平移副本的路，所以新边不能连接两个轻端点。按剩余类连通所需的最少边数再筛选，详见 [推导](../notes/necessary_conditions.md)。

标准配对及替换支撑均在取负下不变。固定一对 x 和 −x，比一比新匹配中 x 的配偶 y 与 −x 的配偶的相反数 z。若 y=z，两个新边无向差相同。故只需检查 y<z，另一半由取负给出。小阶 q=9、15、21 对每个支撑都验证了通过全部位移的叶数恰为原来一半。该模式和前述路径筛选一样只保证保留满分解的代表。

```powershell
& "runs/replay/bin/pattern.exe" 65 10 0 1 runs/demo10 0 light
& "runs/replay/bin/pattern.exe" 65 14 0 1 runs/back14 $until light-reverse
```

降序版遍历补集的递增掩码，要求 k 小于全部原边数。其断点第 5 项是下一补集掩码，第 6 项是已从高端遍历的支撑数量，后缀为 `.light-reverse`。两个方向是否有交叠必须按序号区间核对。第 10 层在两种遍历下的支撑数、结点数及直方图逐项相同。

## 重合边界搜索

`runs/replay/bin/overlap.exe 0 1 runs/boundary_new $until` 按序号检查 7,934 个点轨道支撑。参数与断点布局同七轨道搜索，余块现在包含 14 条边。第一层枚举 17,221,542 个 X 的核查在 Rust 的 burnside 测试中。给 `--check-x` 模式的标准输入每行提供 X 的八个空格分隔顶点，输出输入行数、可接成至少一个余块的行数和提前闭圈剪枝前的余块数。[单独的 Python 核查](necessary_conditions.py) 对随机种子 23065 的 4096 个 X 以查表连接两类匹配，结果依次为 4096、524、775，已加入整合回归。

附加 `--external` 时，`overlap` 将固定点内边数改成零，并把前缀加上 `.external`。此模式只检验重合 22 且有四个双边轨道的子型。含一条固定边及三个双边轨道的情形不由这个开关处理。

## 阶 5 子群的多 starter 路线

[多 starter 笔记](../notes/multistarter.md) 给出所用的附加条件、配置与分层试验。以下命令运行相同商模板下的所有实际提升，逐行独立选择，不要求提升相同。去掉 `--engine` 后采用相同遍历顺序的纯 Python 参考实现。每次应使用相同的种子、投影半径和独立前缀。

```powershell
$until = [DateTimeOffset]::Now.AddMinutes(20).ToUnixTimeSeconds()
python -B search/common_projection.py runs/common_new --until $until --engine runs/replay/bin/projection_lifts.exe
```

Rust 程序按每批 32 个商模板接收二进制输入，返回节点数、合格匹配表与兼容前缀直方图。Python 驱动核验目标解、管理 SQLite 断点和汇总 JSON。限时以批次为界，当前未提交事务可在下次运行时重算。

### 阶 13 子群的进一步修补

编译后的 [local_projection](local_projection.rs) 复用 [Python 探索器](multistarter.py) 的固定商起点限制。对每个差依次考虑在模 5 余数内的平移。被占用端点的原边必须随之更换，所需总数超过给定半径时剪枝。累计前缀只在整层完成后写入 JSON，部分断点不能当作已排除整层。

```powershell
$until = [DateTimeOffset]::Now.AddMinutes(15).ToUnixTimeSeconds()
& "runs/replay/bin/local_projection.exe" orbit16 13 runs/new_h13_a $until
& "runs/replay/bin/local_projection.exe" translation28 13 runs/new_h13_b $until
```

最后一个参数为绝对 Unix 时间。连续运行同一前缀会从 `.local` 记录的最小替换标签分支恢复，未完成的分支重算。第 1 行是中心、半径、下一分支号、递归结点数。第 2 行是原始匹配数和行内合格数的两组直方图。后续各行分别编码一个合格匹配的配偶向量。相邻行相容图只在完整枚举行内匹配后构造，超时会在下次重新构造。

## 重放本次计数

`python -B search/report.py --output results/run_summary.json` 核对各层的截止掩码、分片序号、直方图、独立支撑计数和已冻结样本。阶 13 子群的两中心半径 17 取各自最完整的单次运行。旧的前向、逆向第 14 层必须检查序号范围是否相交。运行此命令需本次实验的原始前缀。

`python -B search/mixed_report.py --output results/mixed_projection_summary.json` 核对 [混合投影两段](../notes/mixed_projection.md) 的商层压缩记录数、逐词测试数、完整性标志和两个实现生成的所有模板匹配池。两个 Python 审计脚本都需要开启断言，请勿用 `python -O`。它们不等同于独立重证整个搜索的完备性。
