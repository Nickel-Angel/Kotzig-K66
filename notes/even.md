# 双极点偶 starter 搜索器

构造与证明见 [文献记录](literature.md) 最后一节。源文件为 `search/even.rs`，只用 Rust 标准库。默认 66 点，支持 6 至 66 间的偶数阶。以下 PowerShell 命令在本项目根目录执行。使用新前缀可避免覆盖既有实验。

```powershell
New-Item -ItemType Directory -Force -Path runs | Out-Null
rustc --edition=2021 -O search/even.rs -o runs/even.exe
rustc --edition=2021 -O --test search/even.rs -o runs/test_even.exe
runs/test_even.exe
runs/even.exe --order 8 --prefix runs/example8 --seed 1 --paths 1
python verify_k66.py --order 8 runs/example8.json --summary
runs/even.exe --prefix runs/example66 --seed 661 --paths 8
runs/even.exe --prefix runs/example66 --seed 661 --paths 64 --resume
python verify_k66.py runs/example66.json --summary --checks-only
```

按时间运行可以用 `$deadline = [DateTimeOffset]::Now.AddMinutes(10).ToUnixTimeSeconds()` 和 `runs/even.exe --prefix runs/tenmin --seed 662 --until $deadline`。传入的是绝对 Unix 秒。程序按整条投影路径检查截止时间。设置 `--paths` 时采用累计条数，和时间上限同时使用时先到者生效。若找到 P1F 立即记录并退出。各进程仅用一个线程，不同进程必须用不同文件前缀，建议分配不同种子。

## 计数、断点与输出

- `PREFIX.state` 保存文本字段。依次为 `even-v1`、投影阶 m、初始种子、SplitMix64 当前状态、路径计数、已尝试的提升计数、最佳 k 加 1（0 表示未搜索）、最佳提升掩码、最佳路径。每 30 秒、出现新纪录和退出时在路径边界写入。使用临时文件再重命名。中断后沿用阶和种子，添加 `--resume` 并提高上限即可。最后一次保存后的工作可能重做。
- `PREFIX.json` 给出完整的 `factors`、投影路径、提升掩码及 `good_pairs`、`bad_shifts`。66 点时普通点为 0…63，极点为 64、65，前 64 行是平移因子，最后一行是反足因子。Python 验证器忽略搜索器的分数字段，重新展开并计数。近解正常返回码为 1，完整 P1F 为 0。
- `evaluated` 统计尝试的二进制赋值，包含由上界提前淘汰者。路径随机抽样，允许重复，各任务首条路径都取 Walecki 路。各进程尝试量之和不能当成独立同构类数。
- 若 m 为偶数且大于 2，取首个投影距离 1 的提升为低距离。此时 `lift_mask` 的第 0 位对应距离 2，依次类推。m 为奇数或等于 2 时第 0 位从距离 1 开始。重复距离的比特为 0 表示第一次取低距离，1 表示第一次取高距离，第二次相反。自反距离 m/2 的比特指定是否跨越上下两层。

## 算法和校验

以随机顺序深搜，从 0 起构造投影路。若在「当前端点和剩余顶点」上，某距离可用边数不足剩余需求，则该分支必不可能完成。每轮 4096 个递归节点预算用完时重启。这个预算引入搜索偏好，不保证均匀采样。

投影路确定后，各边入端所在层是提升比特的仿射函数。程序逐位预计算二进制列，按 Gray 码切换一个列掩码即可得到下一组提升。66 点每条路有 32768 组，除非找到完整 P1F，均会遍历。只要当前通过数加未检项数不再可能严格改善最佳分数，就停止该组测试。

66 点的快速评分对一次平移差 d 采用置换 P = F_d ∘ F₀。A 所在交替圈的长度为其 P 轨道长度的两倍。轨道长等于 33 当且仅当第 33 次迭代回到 A，且第 3、11 次均未回到 A。位于其他连通分量的点将使该条件失败。程序用 256 字节表把各有限点和极点复制到可直接加减 d 的区间，同时处理最多 8 个平移差。写出新纪录时另用直接交替遍历重算得分。

### 首轮回归（2026-12-20）

在 Rust 1.94.0 上上述 5 项内置测试均通过。包括对所有支持阶的显式边划分和所有因子对连通性检查、8192 个 K₆₆ 样本的逐差快慢比较、K₈ 成功搜索、状态重放，以及从 [Pike 的 K₅₆ 数据](https://arxiv.org/pdf/1810.08734) 反求路径并在 8192 种提升中重建原因子。

种子 661 分两次从 8 路续到 64 路，与相同种子一次直跑 64 路得到逐字节一致的状态及候选文件，共 2,097,152 组提升。Python 独立复核 K₈ 为 21/21 对，初始 Walecki 路的 K₆₆ 最优为 1440/2080 对，种子 662 的短跑达到 1504/2080 对。以上仅记录开发期测试，正式长跑另行统计。

