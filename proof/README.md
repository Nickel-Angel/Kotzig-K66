# A perfect one-factorization of K₆₆

**Theorem.** There exists a partition of the edges of the complete graph on 66 vertices into 65 one-factors such that every two distinct one-factors form a Hamilton cycle.

This is a constructive result for order 66. It makes no assertion of uniqueness or priority. The numerical data and verification are self-contained.

## Run either check

In this directory, the two commands below work independently. The first requires only Python 3. The second requires the Lean toolchain named in [lean-toolchain](lean-toolchain), with no additional packages.

~~~text
python -B check.py
lean -j1 K66.lean
~~~

[check.py](check.py) contains both base matchings as integer pairs. It takes no input. [K66.lean](K66.lean) imports only Std and proves the final theorem perfect_one_factorization_K66. Its proof checks the full edge partition, all pairs, and agreement with the two base matchings developed by group multiplication. The recorded [kernel audit](audit.txt) lists only propext, Classical.choice and Quot.sound for this theorem.

## Construction

Let $H=Q_{32}$, the generalized quaternion group of order 32, with $a^{16}=1$, $b^2=a^8$ and $ba=a^{-1}b$. Label $a^{i+8s}b^j$ by $i+8j+16s$, where $0\le i<8$ and $j,s\in\{0,1\}$. Use two copies of H, indexed by 0 through 31 and 32 through 63, and two extra vertices 64 and 65.

For $g\in H$ let $L_g$ act on the two copies by left multiplication and fix the extra vertices. The rule on normal forms is
$$
(a^u b^v)(a^w b^t)=a^{u+(-1)^v w+8vt} b^{v\oplus t}
$$
with the exponent of a reduced modulo 16. Take the two matchings P and R at the start of the Python file. The last matching M pairs the extra vertices and joins each group element to its translate by $a^8$ in the same copy. The family is
$$
\{L_gP:g\in H\}\ \cup\ \{L_gR:g\in H\}\ \cup\ \{M\}.
$$

## Finite proof

The two base rows and M use each vertex exactly once. All translates inherit this property. The program removes every sorted edge from the set of all 2,145 unordered pairs. A second removal would fail. The final set is empty.

Given two rows with partner involutions f and h, start at 0 and take 66 steps, alternating f and h. For all 2,080 choices the walk visits each vertex exactly once before returning to 0. Since the union is 2-regular, this proves it is a single Hamilton cycle.

Lean checks the same mathematical statement using a different certificate. Each two-colour graph has an integer rank at each vertex. Every vertex other than 0 has a neighbour of strictly smaller rank. Induction therefore gives a path to 0. The edge partition gives degree two. Solution66Compact.agreement identifies this explicit certified family with the two-row construction above. No result from the search is needed as an assumption.

## 中文说明

单独执行本目录的 check.py 即可重建并逐对复核。K66.lean 只导入 Std，使用 Lean 4.36.0，内含图论定义、显式数据、紧凑展开及存在性证明。完整结果覆盖 65 个完美匹配、2145 条边和 2080 对哈密顿圈。
