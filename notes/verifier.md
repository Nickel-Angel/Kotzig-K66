# 独立校验器与回归结果

**已通过的正例**　运行 python -B verify_k66.py results/k66_solution.json --summary 应返回 0。运行 python -B check_solution.py 会另查紧凑重建、群作用、Lean 数据与全部圈证书。

项目根目录的 `verify_k66.py` 只用 Python 标准库。它从边表独立重建所有匹配，不调用搜索器，也不采信候选中的分数。以下命令从项目根目录执行。

```powershell
python -B verify_k66.py results/k66_orbit16.json --summary
python -B verify_k66.py lean/examples/k6.json --order 6
python -B -m unittest discover -s tests -p "test_verify*.py" -v
```

第一条检查归档的 1950 分样本，预期返回 1。退出码 0 表示 P1F，1 表示边划分合法但有失败的因子对，2 表示输入错误。报告以一行 JSON 写入标准输出。输入错误写入标准错误。文件名用 `-` 可从标准输入读取。

## 数据和输出

默认检查 $N=66$，可用 `--order N` 指定其他不小于 4 的偶数。输入为 UTF-8 JSON 对象，仅允许以下两种表示之一。若给出 `order`，必须与命令行一致。顶点、因子均从 0 编号。

* `{"order":6,"starter":[[1,4],[2,3]]}` 表示模 $m=N-1$ 的归一化单 starter。给出 $N/2-1$ 对，端点在 $1,\ldots,m-1$。校验器把每条边平移 $t$ 并补边 $\{t,m\}$ 得到 $F_t$，其中 $m$ 是无穷点。
* `{"order":4,"factors":[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]]}` 给出全部匹配。每个匹配含 $N/2$ 对，端点范围是 $0,\ldots,N-1$，允许任意构造。

Python 入口为 `verify(data, order=66, *, invariants=True, include_elements=False, include_train_certificate=False)`。返回可 JSON 序列化的字典，非法分解抛出 `ValueError`。底层接口包括 `build_tables(data, order)`、`cycle_type(a, b)`、`automorphisms(mate, color)` 和 `train(mate, color, include_certificate=False)`。后三者以已验证的匹配行或表为输入。

| 项目 | 解释 |
|---|---|
| `factor_count`、`edge_count`、`pair_count` | $K_{66}$ 应依次为 65、2,145、2,080 |
| `perfect`、`hamiltonian_pairs`、`failed_pair_count` | 所有因子对的判定、通过数和失败数 |
| `cycle_types`、`failed_pairs` | 每种圈长多重集的计数，以及每个失败对的 `i,j,cycles`。`--summary` 省略后者 |
| `good_shifts`、`bad_shifts`、`shift_cycle_types` | 仅单 starter 输出。分别为成功差类数、失败差类列表和按 $d=1,\ldots,(m-1)/2$ 排列的圈型 |
| `automorphisms` | 群阶、生成元和顶点轨道。`--list-automorphisms` 附全部置换，数组第 $x$ 项是 $x$ 的像 |
| `train` | 顶点数、入度直方图、到圈距离直方图、有向圈的长度与个数、规范编码摘要。`--train-certificate` 附完整编码 |

`--checks-only` 相当于 `invariants=False`，省略自同构和 train，保留全部边划分及哈密顿性检查。

## 正确性依据

边表先检查顶点类型、范围、自环和每个因子内的顶点唯一覆盖。构造伙伴表 $M_f(x)$ 与边所属因子 $C(x,y)$，对重复占用或未覆盖的无序边报错。任意两个匹配的并集此时是简单 2-正则图。从每个未访问顶点开始交替走两种颜色，到原点时记录圈长。只有圈长列表恰为 $[N]$ 才通过。单 starter 也逐对检查，额外核对同一无向差类上的圈型一致。

### 自同构

对所有 $p(0)$ 逐一分支。若 $p$ 是自同构，边 $\{0,x\}$ 决定因子的像，故 $x\ne 0$ 时满足

$$
p(M_{C(0,x)}(y)) = M_{C(p(0),p(x))}(p(y)).
$$

反过来，满足这些式子的顶点双射将每个因子的每条边送到同一个目标因子。因为 $x\mapsto C(0,x)$ 遍历所有因子，这足以推出自同构。程序对互异非零 $x,y$ 逐一施加等式，$y=0$ 或 $y=x$ 的等式自动成立。有新像被迫确定就继续传播，冲突即回溯。不能继续传播时，选最小尚未定像的顶点，枚举所有未占用的像。这样每个自同构恰好出现一次，无穷点也可移动。最后再用生成元闭包与枚举结果做集合相等检查。

对 P1F，定下 $0,1,2$ 的像后，因子 $C(0,1),C(0,2)$ 的交替走法就遍历所有顶点，因此至多考查 $N(N-1)(N-2)$ 个三元像。一般非完美分解可能需要更多分支，且完整枚举内存随群阶增长。批量筛选此类输入时可用 `--checks-only`。

### Train

按 [Dinitz–Wallis (1991), §2, p. 164](https://combinatorialpress.com/article/ars/Volume%20032/volume-32-paper-16.pdf#page=4)，函数图的后继为

$$
(\{x,y\},f) \longmapsto (\{M_f(x),M_f(y)\},C(x,y)).
$$

保留自环。$K_{66}$ 对应 $\binom{66}{2}\cdot65=139425$ 个 train 顶点。入度直方图第 $i$ 项为入度 $i$ 的顶点数。距离直方图采用 [Gill–Wanless, §4](https://arxiv.org/pdf/1905.07535#page=5) 的到有向圈最短距离，圈上点距离为 0。

反复剥去入度为零的点，每个弱连通分量留下一个有向圈。对所有挂在圈上的有根入树，自底向上按高度、再按有序子树编号多重集的字典序编号。沿有向圈记录树编号，取最小循环移位，不做反向翻转。规范编码是树类型表与有向圈词频表，两者可以重建无标号 train。摘要为该编码以紧凑 JSON（无空格）序列化后的 SHA-256，精确比较可直接比编码。相同 train 不保证一般分解同构，单独的信息摘要也不参与 P1F 判定。

## 本机回归

Python 3.14.2 下 9 项测试通过，涵盖错误输入、退出码、全置换枚举对照、无哈密顿因子对的分解、重标号、三字符字母表上长度至 7 的最小循环移位，以及全部 $4^4$ 个四顶点函数图的规范编码与穷举同构对照。

| 样例 | 哈密顿因子对 | 自同构群阶 | 核对项 |
|---|---:|---:|---|
| $K_6$ 标准反向配对 | 10 / 10 | 120 | 枚举所有 $6!$ 个顶点置换对照 |
| $K_8$ 用按位异或配对 | 0 / 21 | 1,344 | 每个并集都是 $4+4$ |
| [Gill–Wanless 式 (2)](https://arxiv.org/pdf/1905.07535#page=2) 的 $K_{16}$ | 105 / 105 | 7 | 两个长度 7 的因子轨道与一个固定因子 |
| [Gill–Wanless §4](https://arxiv.org/pdf/1905.07535#page=5) 的刚性 $K_{16}$ | 105 / 105 | 1 | 入度序列 $[598,748,332,102,18,2]$ |
| $K_{66}$ 标准反向配对 | 1,560 / 2,080 | 3,120 | 入度序列 $[3900,131625,3900]$ |

最后一行用 $\{i,65-i\}$（$1\le i\le32$）。失败差类为 $5,10,13,15,20,25,26,30$。其中 390 对分成 $14+26+26$，130 对分成 $6+6\times10$。该例是合法的 1-因子分解，未达到 P1F 的要求。
