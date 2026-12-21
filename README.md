# K₆₆ 的完美 1-因子分解

**已找到并用 Lean 4.36.0 证明。** 65 个完美匹配将 2,145 条边恰分一次，任意两个不同匹配的并都是单个 66 圈。完整自同构群为 $Q_{32}\times C_2$。

[正式论文 PDF](paper/perfect_one_factorization_k66.pdf) · [LaTeX 源码](paper/perfect_one_factorization_k66.tex) · [单文件 Lean 证明](proof/K66.lean) · [单文件 Python 核验](proof/check.py) · [两张基表与证明](notes/k66_solution.md) · [完整数据](results/k66_solution.json) · [精简数据](results/k66_solution.compact.json) · [全检结果](results/k66_solution.report.json) · [Lean 定理](lean/Solution66Compact.lean) · [第二轮报告](notes/round2.md)

~~~powershell
python -B check_solution.py
Set-Location lean
lake build Solution66Compact DirectLaws
~~~

Python 复核只需要标准库。Lean 的入口为 Solution66Compact.existence，结论是 Kotzig.HasP1F 66，证明不需要 Python 或 Rust。另有一个[可单独复制的重建器](search/k34_rebuild.py)，以及按[成功参数重放的 Rust 搜索](notes/groups64.md)。本项目仅证实 K₆₆ 实例。

## 第一轮历史结果

[12 小时研究报告](notes/final_run.md)记录此前的部分成果。已用 Lean 4.36.0 证明，受乘子 16 保持的规范化循环构造恰能达到 1950/2080。[研究笔记](notes/k66_analysis.md) 给出构造、上界与复杂度，[文献记录](notes/literature.md) 区分原论文与本次推导。

| 可核验结果 | 证据 |
|---|---|
| 乘子 16 不变的规范化循环构造恰能达到 1950/2080，且不能再高 | [starter](results/k66_orbit16.json) · [完整报告](results/k66_orbit16.report.json) · [Lean 最优性](lean/Orbit16.lean) |
| 循环 P1F 若存在，保持规范化基因子的单位乘子只能是 1 | [Lean 乘子定理](lean/Multiplier.lean) |
| 仅有平移对称性的样本，1820/2080 | [starter](results/k66_translation28.json) · [完整报告](results/k66_translation28.report.json) · [Lean 证书](lean/Translation28.lean) |
| 广义四元数群的小阶 K₁₈ 正例，136/136 | [匹配表](results/k18_quaternion.json) · [Lean 证书](lean/Quaternion18.lean) |
| 受限族穷举、随机试验与中途决策 | [实验日志](notes/progress.md) · [定时快照](notes/checkpoints.md) · [代数搜索](notes/algebra_checkpoints.md) |

本次检查分三个层次。Lean 证明的是指定命题。[独立 Python 校验器](verify_k66.py) 核查具体数据，包括完整自同构群与 Dinitz–Wallis train。Rust 的限定族穷举及抽样日志没有作为 Lean 的证明前提，也没有据此断言任意 K₆₆ 分解不存在。

## 数据和复现范围

* [主搜索断点汇总](results/run_summary.json)列明完整层与截断层。[混合投影汇总](results/mixed_projection_summary.json)包含两个互不重叠区间及 6,156 个匹配池的交叉复核结果。[详细分支报告](notes/mixed_projection.md)说明如何从源代码重做检查。
* 研究包保留源代码、证明、测试、分析和代表性数据。补充断点包中的 `runs` 目录包含重放统计所需的原状态及混合投影数据库。将两个包解压到同一个空目录即可执行 `python -B search/report.py` 和 `python -B search/mixed_report.py`。它们只复核既有记录，无需重跑全部搜索。两包分别带有文件摘要清单。
* 使用已有工作区时，原始断点和进程日志仍在 `runs` 下。新实验请另设输出目录。完整代码只依赖 Python 标准库、Rust 标准库和指定 Lean 工具链。Windows 保活辅助脚本不参与数学验证。

## 快速复核

在本目录打开 PowerShell。校验器只需 Python 3.10 或更新版本。合法但不完美的样本返回 1，完美样本返回 0，非法输入返回 2。删去 `--summary` 可查看每一对失败因子的编号和圈长。

```powershell
python -B verify_k66.py results/k66_orbit16.json --summary
python -B verify_k66.py results/k66_translation28.json --summary
python -B verify_k66.py --order 18 results/k18_quaternion.json --summary
python -B -m unittest discover -s tests
python -B search/run.py --test
```

最后一行还需要 Rust，包含构建和小阶正例回归。重新搜索和断点续跑见 [搜索说明](search/README.md)，输入格式与算法见 [校验器说明](notes/verifier.md)。

```powershell
$env:PATH = "$HOME/.elan/bin;$env:PATH"
Set-Location lean
lake build
lake env lean -j1 Translation28.lean
lake env lean -j1 Quaternion18.lean
```

[Lean 工程说明](lean/README.md) 含生成任意新候选证书的命令，[公理记录](lean/audit.txt) 含本机运行输出。主文件 [PerfectOneFactorizationK66.lean](lean/PerfectOneFactorizationK66.lean) 的 `certifyK66` 需要成功证书，不能单独证明存在性。

