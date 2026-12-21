# K₆₆ 的 Lean 4 验证工程

**已证明 K₆₆ 存在 P1F。** [Solution66.lean](Solution66.lean) 的 Solution66.result 无条件给出 HasP1F 66。[Solution66Compact.lean](Solution66Compact.lean) 的 fromBases 和 existence 还把结论连到两张基表的群作用展开。仅检查解时运行以下命令。

~~~powershell
lake build Solution66Compact DirectLaws
python -B audit_solution.py
~~~

[主公理审计](audit-solution.txt)与[全新目录编译](audit-solution-clean.txt)均通过。普通的 lake build 还检查 11 阶自同构排除和第一轮的主要结论。见[完整构造](../notes/k66_solution.md)和[独立审阅](../notes/solution_audit.md)。

**首轮受限结论**　[Orbit16.lean](Orbit16.lean) 中的 `Candidate66.restricted_optimum` 证明，在由模 65 归一化 starter 展开、且基因子受乘子 16 保持的构造中，最多有 **1950 / 2080** 对因子的并为哈密顿圈。[固定样本](../results/k66_orbit16.json) 达到这个上界，仍有 130 对失败。此结果没有回答任意 K₆₆ 上的 P1F 是否存在。

## 复现

在此目录运行，只有 Python 脚本需要 Python 3.10 或更新版本。Lean 工程只导入随工具链提供的 Std 和项目自己的模块，无 Mathlib 依赖。本机另装了 4.37.1，项目通过 [lean-toolchain](lean-toolchain) 固定为 `leanprover/lean4:v4.36.0`。实际运行的 Windows x86-64 版 Lean 提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Lake 版本为 `5.0.0-src+611c117`。若 Windows 当前会话尚未找到 elan，可先执行下方首行。

```powershell
$env:PATH = "$HOME/.elan/bin;$env:PATH"
lean --version
lake --version
lake build
python -B -m unittest -v test_make_certificate
```

默认构建还保留首轮的 Orbit16 和 Regression。`lake build Regression Restricted` 只编译小阶回归、通用接口与代数障碍。`lake build Orbit16` 包含整份 K₆₆ 证书和受限最优性。Lake 会重用已有模块。想重新让内核检查大证书，可在构建后单独运行 `lake env lean -j1 NearK66.lean`。第二轮的 11 阶自同构定理与子族验证另用 `lake build NoEleven PartialRegression`。

[本机编译及公理审计](audit.txt) 保留了 `#print axioms` 的结果。列出的定理都只使用 `propext`、`Classical.choice` 和 `Quot.sound`。正式 Lean 源码中无 `sorry`、`native_decide`、`decide +native` 或自定义公理。有限检查用 `decide +kernel`，普通证明也只通过标准内核检查。公理依赖的判断参见 [Lean 手册](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)。

## 从数据生成新证书

输入是 JSON 对象，顶点编号从 0 起。`order` 若提供必须和命令指定的阶数相同，缺省目标为 66。必须恰好提供下表一项。评分和日志字段均不参与生成。

| 字段 | 数据含义 | 例子 |
|---|---|---|
| `starter` | 归一化有限边列表，省略 `{0,∞}`。模数为阶数减一，无穷点取最后一个标签 | [K₆](examples/k6.json) |
| `factors` | 所有因子的显式边表，每个因子为数组 `[[u,v], …]` | [K₄](examples/k4.json) |

```powershell
python make_certificate.py --order 4 examples/k4.json Generated4.lean
lake env lean -j1 Generated4.lean
python make_certificate.py --assess ../results/k66_orbit16.json Generated66.lean
lake env lean -j1 Generated66.lean
python make_certificate.py --order 68 examples/k68.json Generated68.lean
lake env lean -j1 Generated68.lean
```

对于新的 K₆₆ 候选，用 `python make_certificate.py candidate.json GeneratedNew.lean`，再执行 `lake env lean -j1 GeneratedNew.lean`。省略 `--assess` 时，生成器会拒绝有任意失败对的输入。加上该参数后，未满分的候选会得到精确评分及该分解不完美的定理。生成器报错时请勿检查同名旧文件。只有 Lean 退出码为 0 且公理审计正常的结果可以作为机器证明。

[生成器测试](test_make_certificate.py) 重算并对照 [NearK66.lean](NearK66.lean) 的全部文字。输入检验、广度优先搜索、打包和声称的分数都在内核信任边界之外。对于 `starter`，Lean 还逐行验证独立定义的平移展开恰等于打包后的匹配表。对于 `factors`，Lean 定理直接指向文件中的打包表，JSON 解析过程没有在 Lean 中形式化。打包器每项用一个字节，支持 4 到 256 的偶数阶，实际测试到 68 阶。

## 定理和检查机制

| 模块 | 主要用途 |
|---|---|
| [PerfectOneFactorizationK66.lean](PerfectOneFactorizationK66.lean) | `Graph n` 是 `Fin n` 上的邻接关系。`OneFactor` 要求无自环、对称且每点恰有一个邻点。`OneFactorization` 用 `n−1` 个匹配唯一覆盖每条非环边。`HamiltonCycle` 要求简单、连通、每点恰有两个不同邻点。`P1F` 要求每一对不同匹配的并图满足此谓词。`Kotzig.Certificate.certifyK66` 是由分解检验和 65 行证书推出 `HasP1F 66` 的条件定理。 |
| [Assessment.lean](Assessment.lean) | `score_sound` 逐对证明标记位与哈密顿性质等价，`ExactScore` 统计所有 `j < i` 的成功位，且包含一因子分解条件。 |
| [Cyclic.lean](Cyclic.lean) | `agrees_sound` 把各行相等提升为打包表与给定 starter 全体平移构造的相等。 |
| [Multiplier.lean](Multiplier.lean) | `Kotzig.Multiplier.starter_multiplier` 证明归一化循环 starter 若诱导 K₆₆ 的 P1F，则保持基因子的任何单位乘子均为 1。 |
| [Restricted.lean](Restricted.lean) | `forced_failure` 证明乘子 16 不变时，下标模 13 同余的因子对必失败。`starter_bound` 给出上界 1950。 |
| [NearK66.lean](NearK66.lean) 与 [Orbit16.lean](Orbit16.lean) | `Candidate66.fromStarter` 证明指定 starter 的精确得分与非完美性，`Candidate66.restricted_optimum` 还证明该例确实受乘子 16 保持，并把它与全族上界合并。 |
| [Regression.lean](Regression.lean) | K₆ 正例 10/10，K₁₀ 的 patterned 分解 27/36，另检查篡改的颜色表与虚假成功标记会被拒绝。 |

分解检查验证邻点范围、无固定点、对合与颜色表的双向一致性。任一匹配对由此具有恰好两个不同邻点。对连通证书，顶点 0 是根，每个其余顶点都需有一个秩更小的邻点，沿秩下降必能到达根。对不连通证书，至少两个顶点标签不同，且两匹配都保持标签，因此任何路径都无法跨越标签类。两个方向都得到证明。

乘子证明使用 [Maciosowski 的乘子障碍](https://arxiv.org/pdf/2610.20408v1) 的固定点思路。Lean 先证明保持基因子可经平移共轭提升到所有因子，再核查每个非平凡单位的自身、平方或四次幂。若有非平凡作用固定一个顶点和两个因子，它会沿二色圈固定所有顶点。若幂为负一，则颜色 0 和 5 的并图保留含无穷点的模 5 零类。对乘子 16，将作用平移到各个中心，恰好强制 13 个同余类内部的 `13 × C(5,2) = 130` 对失败。连通性验证与分块内核检查也可对照 [Uyar 第 6 节](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf?v=c51048cb)，本工程独立使用下降秩与割集。

## 实测

2026 年 12 月 20 日，默认构建通过。K₆₆ 见证模块单独一次 Lake 构建用时约 35 秒。并行搜索期间以低优先级直接运行 Lean 单线程，K₆₆ 证书用时约 79 秒，观测峰值工作集约 693 MiB。[K₆₈ 对照组](examples/k68.json) 采用模 67 的 patterned starter，2211 对全部通过，生成出的存在定理和 starter 定理均已核验，用时约 95 秒，峰值工作集约 706 MiB。耗时随系统负载而变。

后续另有非交换群路线的 [K₁₈ 回归证书](Quaternion18.lean)。用 `python make_certificate.py --order 18 ../results/k18_quaternion.json Quaternion18.lean` 生成，`lake env lean -j1 Quaternion18.lean` 独立编译。该定理验证明确的因子表，不要求信任生成表的群运算程序。它作为可选检查，未添加到默认构建。

## 第二个 K₆₆ 证书

[Translation28.lean](Translation28.lean) 单独检查[仅有平移对称性的样本](../results/k66_translation28.json)。为避免和默认目标重名，生成后将命名空间从 Candidate66 改成 Translation28。执行下列命令后，内核会核验恰好 1820 对成功、分解并不完美，以及显式匹配表来自所给 starter。该独立复核和 K₁₈ 的四元数正例均不在默认构建中，输出已附在 [audit.txt](audit.txt)。

```powershell
lake env lean -j1 Translation28.lean
lake env lean -j1 Quaternion18.lean
```

## 全新构建复核

12 月 21 日，在空构建目录中复制项目的 Lean 源文件、工具链和 Lake 配置。重新用 JSON 生成两份 66 点证书与 18 点证书，统一第二份 66 点证书命名空间后，逐字符比对归档源码一致。默认 19 项构建全部成功，再分别检查 K₆₆ 的第二份证书以及 K₁₈、K₄、K₆₈ 正例。[复核日志](audit-rebuild.txt)与[原始记录](audit.txt)各有 28 条公理输出，均只依赖 propext、Classical.choice 和 Quot.sound。

## 任意 k 个两两相容的因子

[Partial.lean](Partial.lean) 的 `CompatiblePrefix F k` 要求完整的边划分，并要求前 k 个因子中每一对都形成哈密顿圈。`CompatiblePrefix.restrict` 从中得到 `PartialP1F`，即以 `Fin k` 编号的 k 个完美匹配，显式证明边集两两不交和二色并图的哈密顿性。`HasPartialP1F n k` 声明这样的子族存在。这里 k 是子族大小的下界，没有极大性或最优性含义。取 `k = n-1` 时可用 `CompatiblePrefix.full` 得到原先的 `P1F`。

[生成器](make_partial.py) 默认阶数为 66，使用 `--k 39` 检查原 JSON 顺序的前 39 行，或用 `--indices 0-31,64` 将指定的 33 行提到最前，其余行保持原次序。行号从 0 开始，范围含两端，两选项互斥。生成文件头部保留原始行号排列。Lean 证明对象是重排后明列的打包表。JSON 解析和原文件到该表的对应关系不在内核证明之内。无论选多少行，内核都检查所有匹配及每条边的归属。只为选中的二色图提供下降秩，按行通过 `decide +kernel` 验证。

~~~powershell
lake build PartialRegression
python -B -m unittest -v test_make_partial
python -B make_partial.py --order 10 --k 3 examples/k10.json GeneratedPartial10.lean
lake env lean -j1 GeneratedPartial10.lean
python -B make_partial.py --indices 0-31,64 ../results/round2/two_both.json Partial33A.lean
lake env lean -j1 Partial33A.lean
python -B make_partial.py --indices 32-64 ../results/round2/two_both.json Partial33B.lean
lake env lean -j1 Partial33B.lean
~~~

[小阶回归](PartialRegression.lean) 和两份 K₆₆ 的 33 行证书已分别通过 Lean 4.36.0 审核，详见[编译及公理审计](audit-partial.txt)。两份 33 行文件分别声明 `Partial66x33.verified` 和 `Partial66x33.result`，应分开编译。首次命令的生成器若报错，请勿用旧文件继续做证明。另见 [11 阶自同构的排除定理](../notes/eleven.md)及[其公理审计](audit-eleven.txt)。
