# 无固定顶点的三阶自同构和电压提升

本轮使用 $\tau(i,s)=(i,s+1)$，$i$ 为商点，$s\in\mathbb F_3$，实际编号 $3i+s$。固定因子指集合在 $\tau$ 下不变，不要求逐边不动。2026-12-21 试验结果如下。

| 图与商 | 固定因子 | 结果 |
|---|---:|---|
| $K_{18}$，$K_6$ | 5 | 全部 1024 组树规范电压分为 10 轨。逐轨穷举补全，无 P1F。 |
| $K_{18}$，$K_6$ | 2 | 重新核查公开目录中 351 个阶三自同构类，全部符合这种类型。 |
| $K_{30}$，经典两层 $K_{10}$ 删一条跨层行 | 8 | [23 行](../results/round2/voltage30_partial.json)中 253 对全部成环。补齐 29 行后 [328/406 对](../results/round2/voltage30_fill.report.json)成环。 |
| $K_{66}$，经典两层 $K_{22}$ 删任一行 | 20 | 下述四行障碍排除全部电压。 |
| $K_{66}$，循环 $K_{22}$ 删一行 | 20 | 190 行电压矩阵满行秩。[26 行](../results/round2/voltage66_partial.json)中 325 对全部成环。补齐 65 行后 [1036/2080 对](../results/round2/voltage66_fill.report.json)成环。 |

最后两份完整的边划分都是 1-因子分解，均未达到 P1F。不同分解的局部最好成绩不能相加。

## 商图限制与四行障碍

[Ihrig 的群结构限制](https://www.sciencedirect.com/science/article/pii/0095895689900312)与 [Ivanov、Tertitski 的原文](https://arxiv.org/pdf/2611.01807) §3 T4 没有直接排除顶点型 $3^{22}$。其中 T4 针对奇数个素数长度的循环，此处有 22 个。下面的计数与电压条件可从定义直接证明。

设实际点数 $N=3m$，$m=6,10,22$，$f$ 个固定因子，其余分为 $(N-1-f)/3$ 个三元轨道。固定因子不能包含单个纤维内的边，否则会包含三角形。其商为一个完美匹配。若两个固定因子在商中有公共边，则两个纤维组成六点闭集，因而不可能。若商上有两条以上的交替圈，提升后也不连通。故商匹配必须两两边不交且成整圈，$f\le m-1$，$f\equiv2\pmod3$。三个实例的上限分别为 5、8、20。

对商边定向 $i<j$，令 $v_{ij}$ 把 $(i,s)$ 接到 $(j,s+v_{ij})$，约定 $v_{ji}=-v_{ij}$。循商圈前进一周后净层移为**沿实际行进方向**的电压之和。零给三条圈，非零给一条 $3m$ 圈。若存储时总将小编号写在左边，不能直接照因子颜色交替加减，必须同时考虑遍历方向。

**共同二分割障碍。** 设若干商匹配全部横跨相同二分割 $L\mid R$。对每行将所有边定向为 $L\to R$，求行总电压 $S_i$。任两行组成的圈交替由一行向右，另一行向左，故净电压是 $\pm(S_i-S_j)$。所有 $S_i$ 必须互异，最多只有三行。搜索共同割时，两行的商圈已将二分割唯一确定，只须对每对检查它的交替二分割，无需枚举全部割。

两层经典构造 $GA_{2p}$ 使用两份 $\mathbb F_p$。行 $A_c$ 在每层配对 $c-i,c+i$，跨接两个 $c$。行 $B_d$ 把第一层 $x$ 接到第二层 $x+d$，$d\ne0$。故 $GA_{22}$ 有 10 个横跨同一割的 $B_d$，删一行至少余 9，绝无电压可行。若沿用此骨架，至多保留 $11+3=14$ 个固定因子。$GA_{10}$ 必须删去一个 $B_d$ 才能保留 8 行。这个障碍不排除别的 $K_{22}$ 商骨架。

## 线性求解与三种阶数

由前两行的商圈去掉一边得到生成树。在每个纤维内独立平移坐标可将树电压全置零，树上递推解到一个全局平移的差。剩下 $mf/2-(m-1)$ 个变量。将商圈定向向量限制到非树边，形成 $\binom f2$ 行矩阵 $A$。用模 3 消元选独立的原始行，给这些行选非零目标，给自由列任选三元值，再由非奇异子式求主元列，最后检查所有从属行。实际生成时还在 $3m$ 点上逐圈验证。程序见 [voltage.py](../search/voltage.py)。

* $K_{18}$ 的 $f=5$ 给出 $10\times10$ 可逆矩阵。商 $K_6$ 的 15 个匹配中恰有 6 套分解，所用一套的自同构群大小为 120，故它的 $S_6$ 轨道已有 $720/120=6$ 套。于是只需这个骨架。枚举全部 $2^{10}$ 个非零右端，按商自同构、全局电压反号与树规范后重标号得到 [10 个代表](../results/round2/voltage18_frames.json)，轨道大小依次为 120、240、120、80、120、40、120、120、40、24。每一项变换都保持补全存在性。
* $K_{30}$ 取 $GA_{10}$ 删 $B_1$，矩阵 $28\times31$，秩 27，唯一从属行等于两个独立行之差。因此非零右端共 $2^{26}$ 种，每种有 $3^4$ 个规范提升。共有 $5,435,817,984$ 个规范赋值。[四个样本](../results/round2/voltage30_frames.json)只占很小部分。这里没有假定所有可能的 8 行商骨架均从同一个 $K_{10}$ 的 P1F 删除一行而来。
* $K_{66}$ 采用本机搜索得到的 [循环 $K_{22}$](../results/round2/voltage22.json)，独立验证 [210/210 对](../results/round2/voltage22.report.json)。模 21 展开后删第 0 行。矩阵 $190\times199$，秩 190，故精确有 $2^{190}3^9$ 个树规范赋值，尚未商掉全局反号和其他同构。[20 行见证](../results/round2/voltage66_frame.json)中的 190 对均直接验证。在这一骨架上电压阶段容易，主要代价在后续 15 个轨道的兼容性。

## 剩余轨道补全与必要条件

[精确补全器](../search/voltage.rs)沿用 [Ivanov、Tertitski §4.1](https://arxiv.org/pdf/2611.01807) 的因子轨道精确覆盖思想。当前剩余边集在 $\tau$ 下不变。取点 0 的最小尚未使用邻点，选包含这条边的因子作为下一轨道的代表 $M$。任何完整解都有唯一这样的因子。每添一条边就禁止其整个轨道，再按最小空闲点枚举搭档。相对于每个已完成的因子，维护交替路的两个自由端，若提前闭成真子圈则剪掉。对 $M$ 和 $\tau M$ 同时检查两条新边是否触发提前闭圈。三元轨道内部三对等价，且既有因子集合在平移下封闭，故这足以检查三条新行与所有旧行的相容性。程序在首次达到每个深度时另行展开并逐对复算。

* $K_{18},f=5$ 的 [10 个代表](../results/round2/voltage18_exhaustion.jsonl)均完整跑到搜索树结束，共尝试 110,627,204 次添边，无补全。所有代表都遇到过 14 行的相容前缀，不能据此推出任意可行部分分解的最大行数。
* 作为不同证据，读取作者的 [K₁₈ 原始目录](https://github.com/LeAndr-Graph/P1F-Census/blob/main/AllResults/K18_P1F_aut_gt1.txt)（[数据 DOI](https://doi.org/10.5281/zenodo.22238984)，CC0，Git blob cd4e5695de531e553ba5726b9af5add5863cfe54）。目录的群阶统计中，只有阶 3 能被 3 整除。对其中 351 项全数复查边划分、136 个因子对和自同构，直接计数发现 [351 项均只有两条固定行](../results/round2/voltage18_audit.json)。[第 9632 项](../results/round2/voltage_catalogue18_f2.json)已重标到本程序的三阶坐标，[独立验证报告](../results/round2/voltage_catalogue18_f2.report.json)给出自同构阶 3。此交叉检查依赖原目录的收录范围，前述十轨穷举不使用该目录。
* $K_{30}$ 的[第一组电压](../results/round2/voltage30_search.jsonl)尝试 8 亿步，达到 23 行。$K_{66}$ 的[选定电压](../results/round2/voltage66_search.jsonl)尝试 5 亿步，达到 26 行。两者均在预算边界未穷尽，日志计入触发预算停止的下一次调用。这里的行数描述已通过全部两两检查的实际前缀，不能作为理论上界。

单条移动因子 $M$ 在商图上给一个允许重边、自环的三正则多重图。每个纤维的三个端口恰用一次，纤维内边投为自环，计两次度。若投影不连通，$M\cup\tau M$ 也不连通。设还要补 $t$ 个轨道，则任意非空真商点子集 $U$ 的剩余跨割边轨道数，模 2 必等于 $t|U|$，且 $|U|$ 奇时至少 $t$，偶时至少 $2t$。这来自对各三正则连通投影的握手计数。

对单个投影边定向，令起端口为 $s_e$，终端口为 $s_e+v_e$。每个顶点的三端口之和为 0 模 3，得到无符号关联矩阵的线性方程。若投影二分，统一从左往右定向，则两侧方程相减要求 $\sum v_e=0$。若连通且非二分，则无符号关联矩阵在 $\mathbb F_3$ 上满行秩，因为左核在每条边两端取相反值，沿奇圈只能为零。线性条件仍须配合三端口互异检查，总和为零并不排除三者全同。

[放宽版补全器](../search/voltage_fill.py)保留最好前缀，要求剩余边轨道恰覆盖、每个移动轨道内部三对成环，抽样优先保留与已选行兼容对数较多的候选，放宽不同轨道间的相容性。这是纯边条件可行的构造性证据。

* [K₃₀ 完整边划分](../results/round2/voltage30_fill.json)中最后两轨道各 15 个边轨道，填完余下 90 条边。完整分解有 29 个因子，435 条边，自同构群阶 3。
* [K₆₆ 完整边划分](../results/round2/voltage66_fill.json)中最后 13 轨道各 33 个边轨道，恰填完 429 个边轨道即 1287 条边。完整分解有 65 个因子，2145 条边，自同构群阶 3。15 个轨道代表的自环数依次为 5、3、0、2、1、3、1、0、1、2、2、2、0、0、0，合计 22。

因此这两个样本并未遭遇单纯的边划分、端口奇偶或轨道内部圈阻塞。最困难的仍是不同轨道及其与固定因子的全部交叉测试。按当前试验，不建议把大部分算力用于在一个选定的 20 行电压上做无界顺序回溯。

## 复现

以下均从工程根目录运行，输出到实验目录，不覆盖报告见证。命令中每个 JSON 的同名 .txt 是 Rust 使用的配偶数组，第一列为实际点数，第二列为固定行数。新分支可通过更换随机种子或电压样本开始。精确补全器按输入帧独立分片，不保存帧内部的回溯栈。

~~~powershell
python -B search/voltage_test.py -v
rustc --edition=2021 -O --test search/voltage.rs -o runs/round2/voltage_test.exe
runs/round2/voltage_test.exe
rustc --edition=2021 -O search/voltage.rs -o runs/round2/voltage.exe
python -B search/voltage.py --p 3 --out runs/round2/voltage18_check.json
runs/round2/voltage.exe runs/round2/voltage18_check.json.txt runs/round2/voltage18_check 0 0
python -B search/voltage.py --p 5 --count 1 --out runs/round2/voltage30_check.json
runs/round2/voltage.exe runs/round2/voltage30_check.json.txt runs/round2/voltage30_check 800000000 0
python -B search/voltage.py --p 11 --starter results/round2/voltage22.json --out runs/round2/voltage66_check.json
runs/round2/voltage.exe runs/round2/voltage66_check.json.txt runs/round2/voltage66_check 500000000 0
python -B search/voltage_audit.py results/round2/voltage66_partial.json
python -B search/voltage_fill.py results/round2/voltage66_partial.json runs/round2/voltage66_partition.json --samples 64
python -B search/voltage_fill.py results/round2/voltage30_partial.json runs/round2/voltage30_partition.json --samples 128
python -B verify_k66.py runs/round2/voltage66_partition.json --summary
python -B verify_k66.py --order 30 runs/round2/voltage30_partition.json --summary
~~~

最后两条对已知非完美的完整边划分应返回 1。Rust 补全器末两参数为每个输入帧的总尝试上限和绝对 Unix 截止秒，0 表示关闭相应上限。复核公开目录可将原始文件存入 runs/round2/voltage_original.txt，然后执行以下命令。

~~~powershell
python -B search/voltage_audit.py runs/round2/voltage_original.txt --census-output runs/round2/voltage_catalogue18
~~~

