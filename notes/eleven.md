# K₆₆ 的 P1F 不允许 11 阶自同构

[Lean 定理](../lean/NoEleven.lean) `Kotzig.NoEleven.no_order_eleven` 对项目的 `P1F F` 直接量化，顶点是 `Fin 66`，颜色是 `Fin 65`。自同构是顶点双射，逐个把每个因子映到同一家族的某个因子。证明不假定循环作用、starter、特定候选或任何顶点轨道类型。

## 证明

设顶点作用 $g$ 满足 $g^{11}=1$，其诱导的颜色作用写作 $f$。在每个因子中任选一条边，迭代 11 次后两端复原。由于每条边的颜色唯一，$f^{11}=1$。这一步由 `colour_period` 从边归属直接推出。

1. **至少十个固定颜色。** 一个周期整除 11 的作用只有大小为 1 或 11 的轨道。Lean 用模 11 非零元的乘法逆证明，若 $g^k(x)=x$ 且 $0<k<11$，则 $g(x)=x$。对颜色作用逐轨道剥离被移动的颜色，证明它们的数目是 11 的倍数。因 $65\equiv10\pmod{11}$，固定颜色至少有 10 个。见 `ten_fixed`。
2. **存在移动顶点时至多六个固定颜色。** 取 $g(x)\ne x$，令 $y_i$ 为固定颜色 $i$ 中 $x$ 的配偶。若 $y_i$ 固定，则其唯一配偶 $x$ 也固定，矛盾。故每个 $y_i$ 有 11 个不同的轨道点。若两个不同固定颜色的配偶轨道相交，这两个轨道相同，且两个颜色都会把 $x$ 的轨道配到该轨道并反向配回。于是从 $x$ 只沿这两色可达的顶点至多有 $11+11=22$ 个，与该二色图连通且覆盖 66 点矛盾。故配偶轨道两两不交，总数至多 $66/11=6$。见 `mates_disjoint` 和 `six_fixed`。

两界矛盾，故 $g$ 恒等。`trivial_on_vertices` 甚至只要求单向保持关联和顶点的 11 次幂为恒等。`cancel_eleven` 再将这一结论用于 $g^k$，得到若 $g^{11k}=1$，则 $g^k=1$。由此 `no_multiple_eleven` 排除所有阶为 11 的正倍数的自同构。该结论不排除自同构群中没有此类元素的 P1F。

## 编译与审计

在项目的 `lean` 目录中运行以下命令。Windows 若无法直接找到 elan，可先执行首行。

```powershell
$env:PATH = "$HOME/.elan/bin;$env:PATH"
lake build NoEleven
lake env lean -j1 NoEleven.lean
```

本机使用固定的 Lean 4.36.0。以上命令已通过，八项 `#print axioms` 见[编译审计](../lean/audit-eleven.txt)。只出现 `propext`、`Classical.choice` 和 `Quot.sound`，无占位证明、原生求值证明或新增公理。仅模 11 乘法逆的小表使用 `decide +kernel`。`NoEleven` 是独立 Lake 目标，默认构建目标不变。
