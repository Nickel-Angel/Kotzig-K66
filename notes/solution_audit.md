# K₆₆ 完美 1-因子分解的独立复核

**结论。** [完整证明](../lean/Solution66.lean)的 `Solution66.result : HasP1F 66` 证明存在一个 $K_{66}$ 的完美 1-因子分解。[紧凑证明](../lean/Solution66Compact.lean)的 `Solution66Compact.fromBases` 进一步证明文件中列出的两条基因子按指定公式展开就有该性质。复核未发现从证书到通常图论结论的逻辑缺口。结论限于 $K_{66}$，不涵盖一般阶数，也没有断言同构唯一性或文献优先权。

## 定义与证明链

[基本定义](../lean/PerfectOneFactorizationK66.lean)取 `Fin 66` 为顶点，`Fin 65` 为因子编号。`OneFactor` 要求邻接无自环、对称且每点恰有一个配偶，故每个因子是 33 条无向边组成的完美匹配。`OneFactorization.partition` 对每对不同顶点要求唯一一个因子含此边，因子重合或漏边均不可能。

`HamiltonCycle` 要求简单、连通、各点恰有两个不同邻点，顶点数至少为 3。有限简单图中这与单个生成圈等价。任从一点沿边走，每次取异于来路的边，第一次重复只能回到起点，否则某点有三个邻点。所得圈上每个顶点的两条关联边已用尽，连通性排除圈外顶点。反向由单个生成圈立即得到。并图的二度性来自匹配及边归属唯一性。

`checkPartition` 同时验证配偶的范围、无固定点、对合以及颜色表与配偶表的双向一致性。`rows_succ` 验证第 $i$ 行与所有 $j<i$ 的连通证书。每个非零顶点有一个秩严格下降的邻点，故必能到达顶点 0。`certify` 用交换并图两色的等式处理另一方向。于是 65 行恰覆盖 $\binom{65}{2}=2080$ 对，不依赖搜索期间的对称性缩减或分数记录。核心定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`，见[Lean 4.36.0 编译记录](../lean/audit-solution.txt)。

## 紧凑公式与独立重建

按[展开定义](../lean/DirectDevelopment.lean)，每轨的标号 $x\in[0,31]$ 表示 $a^u b^v$，$u=x\bmod8+8\lfloor x/16\rfloor$，$v=\lfloor x/8\rfloor\bmod2$。有 $a^{16}=1$、$b^2=a^8$、$ba=a^{-1}b$。所以 $(a^u)^{-1}=a^{-u}$，$(a^u b)^{-1}=a^{u+8}b$，后一式来自 $(a^u b)^2=a^8$。对每一轨同时左乘，固定顶点 64、65。平移后配偶为 $L_t\circ F\circ L_{t^{-1}}$。第 64 行在两轨内将标号与 16 作按位异或，并配对两极。

`translate_forward` 核查了逆向查表与正向搬运一致。`agreement` 逐一比对 65 行的 4,290 个配偶，给出完整证书与紧凑定义之间的函数等式。[补充群律证明](../lean/DirectLaws.lean)另行核查封闭性、单位元、双侧逆元和结合律。即使不使用群论解释，紧凑构造的 P1F 定理也直接由函数等式得到。

[独立复核程序](../lean/audit_solution.py)只用 Python 标准库，直接读取两份 Lean 源码中的数值。它在 $\mathbb F_{17}$ 上用 $a=\operatorname{diag}(3,6)$ 和 $b=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ 构成 32 个不同矩阵，通过矩阵乘法正向搬运边。两条基因子均恰覆盖 66 点一次。重建后与[紧凑 JSON](../results/k66_solution.compact.json)、[完整 JSON](../results/k66_solution.json)及 Lean 配偶表一致。核查了全部 2,145 条边、2,080 条显式交替生成圈、137,280 个顶点秩值，并验证了交换两轨且互换两极的额外对合。该程序用于交叉检查，Lean 结论无需信任 Python。

在 `lean` 目录可单独复核以下各项。[附加审计](../lean/audit-direct.txt)记录了补充定理的公理依赖、程序结果和源文件摘要。

~~~powershell
lake build DirectDevelopment
lake env lean -j1 DirectLaws.lean
python -B audit_solution.py
python -B make_direct.py --module Solution66 ../results/k66_solution.compact.json CompactCheck.lean
~~~

最后一条只需两个基因子的 JSON。实测生成的 Lean 文本与 `Solution66Compact.lean` 逐字节相同。对新生成文件运行 `lake env lean -j1 CompactCheck.lean` 前应已有 `Solution66.olean`。JSON 解析和文本生成过程本身未形式化。
