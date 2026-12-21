# 双层分解的完整得分与周期限制

**最高实测为 [1,922/2,080](../results/round2/bilayer_review_sk4.json)。** 它将直接使用非零平移的 1,894 分提高了 28 分，仍比 1,950 分的循环近解少 28 分。这里优化完整分解中通过的因子对数。寻找尽可能多的两两相容因子是不同的目标。

## 构造与文献依据

在两层 $A,B$ 各放一份顶点集 $\mathbb Z_{33}$。从循环 $K_{34}$ P1F 删除无穷点，得到缺点为 $i$ 的近匹配 $S_i$。把缺点视为不动点时，$S_i$ 也表示一个对合。任意两个不同近匹配的并是连接其两个缺点的哈密顿路。

* 33 个混合因子 $M_i$ 各自在两层放入 $S_i$，再连接 $A_i B_i$。两条哈密顿路首尾相接，混合因子之间的 528 对全过。
* 另 32 个纯跨层因子 $P_\pi$ 含边 $A_x B_{\pi(x)}$。这些置换需对每个 $x$ 恰好产生除 $x$ 以外的 32 个像。$P_\pi$ 与 $P_\rho$ 相容当且仅当 $\rho^{-1}\pi$ 为 33 圈。
* 收缩 $P_\pi$ 后，混合检验等价于 $S_i$ 与 $\pi^{-1}S_i\pi$ 的并为跨越 33 点的路径。若 $\pi(x)=x+d$，其中 $d\ne0$，后者正是 $S_{i-d}$，故全部 $33\cdot32=1,056$ 项混合检验通过。平移间相容恰要求差可逆，贡献 $31\varphi(33)/2=310$ 对。

[Bryant、Maenhaut、Wanless 的论文定理 1.1](https://users.monash.edu.au/~iwanless/papers/perfactfamily.pdf)说明 $K_{n+1}$ 的 P1F 可给出 $K_{n,n}$ 的 P1F。具体到这里，$S_i S_j$ 在 $i\ne j$ 时是 33 圈，所以 $\{S_0 S_j\}$ 包括恒等置换并给出二部图分解。删去恒等行后，纯行彼此相容，仍需另查与 $M_i$ 的相容性。该文献结论本身不保证双层构造满分。

## 逐行保持 $T_3$ 时的上界

限制每个纯行与 $T_3:x\mapsto x+3$ 交换。于是 $\pi(x)=x+d_{x\bmod3}$，在三个模 3 类上诱导一个商置换。若两个纯行相容，商相对置换必须为 3 圈，故两个商置换同奇偶且不同。任意两两相容的此类纯行最多三个。

设三个偶商置换分别平移 $0,1,2$。固定输入类与输出类，恰有一个偶置换和一个奇置换实现该映射。非对角覆盖要求同类映射出现 10 次，异类 11 次。三个奇置换的重数因各固定一个类而都等于同一个 $b$。三个偶置换的重数是 $10-b,11-b,11-b$，其中 $0\le b\le10$。纯行之间通过数至多为

$$
2(10-b)(11-b)+(11-b)^2+3b^2=341-64b+6b^2.
$$

若 $b>0$，右端至多 301，总分不超过 1,885。若 $b=0$，纯行分为三个组 $\delta=0,1,2$，每个三元组的三个 $d_r$ 同余 $\delta$。相对置换在三个类上走一圈后的总平移为两个三元组坐标和之差。因此两行相容恰要求组号不同、坐标和模 11 也不同。**这一限制下总分至多 $528+1056+341=1925$。** 上界尚未达到，且不能套用到混合使用不同周期的纯行。

## 精确覆盖与核查

在一个组内，三元组的每个坐标须分别把该组所有非零位移各用一次。程序逐组穷举此精确覆盖。组内解按三坐标和模 11 的直方图 $h_\delta$ 合并，每个直方图只需保留混合损失最小者。各组之间纯行不相容的额外对数恰为三个两两内积之和。混合检验只需取 $i=0,1,2$，每项失败的代价为 11 对。

| 起点与见证 | 三组混合全过的覆盖数 | 纯行通过数 | 总分 |
|---|---:|---:|---:|
| [本地 partial33](../results/round2/bilayer_review_a1.json) | 1、9、9 | 320 | 1,904 |
| [本地 d33](../results/round2/bilayer_review_b.json) | 9、55、55 | 332 | 1,916 |
| [Skolem 序号 4](../results/round2/bilayer_review_sk4.json) | 39、31、31 | 338 | 1,922 |

后两行已超过 $1925-11$，一次混合失败就不可能改进。第一行也穷举了每组允许至多一次代表失败的情形，最高分不变，而 $1925-22=1903$。因此每行都是固定起点、固定对角连接、纯行逐一保持 $T_3$ 这一类的精确最高分。

另对两个本地起点的[第一种自配](../results/round2/bilayer_review_scan00.json)、[第二种自配](../results/round2/bilayer_review_scan11.json)与[两层异配](../results/round2/bilayer_review_scan01.json)分别测试了 2,420 组参数。第二层可乘任意模 33 单位，孔对应为 $\lambda(x)=x+h_{x\bmod3}$，其中 $h_0=0$、另两个坐标各取 11 个 3 的倍数。将第二层按 $\lambda^{-1}$ 重标后只看偶商置换且要求全部混合检验通过。只有两种自配的原始单位与恒等孔对应给出了完整覆盖。这个补充扫描没有排除一般的孔对应或非周期纯行。

### 数据来源与复现

[Pike 和 Shalaby 原文](https://www.math.mun.ca/~dapike/publications/JCMCC2003v44.pdf)给出了 Skolem 序列构造 starter 的方法。[作者公开数据](https://www.math.mun.ca/~dapike/publications/P1F/skolem/iso.34)前 61 项各有 32 个位置，把相同数字出现的两个位置从 1 编号后配对即可。后面的扩展 Skolem 序列构造的是 $\mathbb Z_{32}$ 上的 even starter，没有纳入这次计算。对前 61 项分别在同一双层起点上做了混合全过的完整枚举，[分数表](../results/round2/bilayer_review_skolem.json)中每项依次记录序号、得分、三组覆盖数。第 4 项最高，因其超过 1,914，允许混合失败也不可能突破这个表的最高分。

[独立校验结果](../results/round2/bilayer_review_sk4.verify.json)确认 65 个因子覆盖 2,145 条边，1,922 对单圈，155 对分成三个 22 圈，另三对分成十一个 6 圈。自同构群阶为 66。三组位移和直方图按余数 0 至 10 依次为

~~~text
0 0 0 4 1 0 0 1 4 0 0
1 0 7 0 1 1 0 0 0 0 1
1 1 0 0 0 0 1 1 0 7 0
~~~

三对内积均为 1，因此恰差上界三分。以下命令从结果内嵌的 $K_{34}$ 起点重新生成全部 65 个因子，并用独立程序逐对核查。验证退出码 1 表示合法分解仍有失败对。

~~~powershell
python -B search/bilayer_review.py results/round2/bilayer_review_sk4.json runs/round2/bilayer_review_replay
python -B verify_k66.py runs/round2/bilayer_review_replay.json --summary
python -B search/bilayer_review.py results/round2/bilayer_review_a1.json runs/round2/bilayer_review_repeat_a --budget 1
python -B search/bilayer_review.py results/round2/bilayer_review_b.json runs/round2/bilayer_review_repeat_b
python -B search/bilayer_review.py results/round2/bilayer_review_a1.json runs/round2/bilayer_review_cross --scan-b results/round2/bilayer_review_b.json
~~~

若已将作者原始纯文本表保存为 runs/round2/iso.34，可另外重算整个 61 项评分表。

~~~powershell
python -B search/bilayer_review.py runs/round2/iso.34 runs/round2/bilayer_review_all --skolem
~~~
