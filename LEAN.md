# 推广交换子的 Lean 4 形式化

这里沿用[十篇文章](articles/README.md)的编号。先读[逐篇索引](#逐篇索引)可以找到每个结论的假设和证明。十篇都有对应模块，仍有部分论证待完成，尤其是第七篇的非幂零下界与第八、九篇的一般系数问题。

## 复现检查

安装 elan 与 Git 后，在仓库根目录运行

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[lean-toolchain](lean-toolchain) 固定 Lean 4.37.0。[lakefile.toml](lakefile.toml) 固定 Mathlib 提交 `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`，[lake-manifest.json](lake-manifest.json) 记录依赖版本。首次运行要下载依赖。缓存命令可以省去本地编译 Mathlib 的大部分时间。

[Commutators.lean](Commutators.lean) 导入全部证明。[Audit.lean](Audit.lean) 遍历 `GC` 命名空间内的定理和公理声明，递归收集证明依赖，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。出现其他公理即报错。这个计数包括 Lean 自动产生的等式等辅助声明。有限枚举使用内核归约，见 `decide +kernel`。证明不调用 Python 验证程序。

想逐条看 Lean 实际检查的命题，可以在根目录新建一个 Lean 文件，写入

```lean
import Commutators

#check GC.Solution
#check GC.period_iff
#check GC.joint_rank
#check GC.Ten.all_lengths
#check GC.brackets_one_iff
#print axioms GC.brackets_one_iff
```

## 从方程组到约束

底域用 $K$ 表示，矩阵阶数为 $d$。`A : Fin l → GC.Mat K d` 指定 $l$ 个输入。`w : Fin m → Fin l` 记录一个有顺序的长度 $m$ 的词。`c : Fin s → (Fin m → Fin l) → K` 给出 $s$ 条方程的全部系数。三个参数互相独立。

[Basic](Commutators/Basic.lean) 中 `alt K l A` 就是 $C_l$。定义使用带符号的排列和，在正特征下也不除以阶乘。`independent` 只需要 $C_l\ne0$ 即可推出输入线性无关。`change_generators` 说明线性换元把 $C_l$ 乘以换元矩阵的行列式。`left_expansion` 和 `right_expansion` 分别按最左、最右因子展开。

[Trace](Commutators/Trace.lean) 中 `Solution c A` 同时要求 $C_l$ 可逆且每个 `form A (c i)` 为零。若 $G$ 可逆且 $GA_i=qA_iG$，`form_traceless` 证明 $q^m\ne1$ 时任意 $m$ 次齐次式的值都无迹。

[Relations](Commutators/Relations.lean) 把固定输入上的求值写成线性映射 $E_m$，它的像为恰长 $m$ 的词空间 $W_m$。`relations_dim` 和 `fiber_dim` 给出

$$
\dim\ker E_m=l^m-\dim W_m,\qquad
\dim(\ker E_m)^s=s(l^m-\dim W_m).
$$

若 $s$ 条方程的系数向量线性无关，则 `relation_bound` 给出 $s+\dim W_m\le l^m$。再由 $W_mC_l\subseteq W_{m+l}$ 和 $C_l$ 可逆，`word_growth` 说明沿同一余数类维数不下降。特别地，若 $d>0$ 且 $m=1+kl$，`relation_bound_one` 得到 $s+l\le l^m$。这些结论给定了矩阵组，尚不能推出一般系数下存在解。

## 逐篇索引

下表省略公共前缀 `GC.`。定理的完整假设可以用 `#check` 查看。

| 文章 | Lean 模块 | 已证明的主要结论 |
| --- | --- | --- |
| [01 二次关系](articles/Lie_application01.md) | [Binary](Commutators/Binary.lean) · [Quadratic](Commutators/Quadratic.lean) · [Odd](Commutators/Odd.lean) | `q_iff` 刻画乘法型解的阶数。`quadratic_iff` 处理两个不同参数，`quadratic_traces` 给出无迹条件。正奇数阶且普通交换子可逆时，`symmetric_independent` 在任意域上证明三个对称二次式线性无关。`quadratic_independent` 在代数闭特征零域加上两迹不同时为零，得到四个有序二次式线性无关。 |
| [02 射影周期](articles/Lie_application02.md) | [Period](Commutators/Period.lean) · [Binary](Commutators/Binary.lean) | `period_iff` 在任意域上处理 $ae-bc\ne0$ 且 $T$ 非标量的情形。可解当且仅当 $T^d$ 为标量矩阵。`translation_iff` 处理 $[X,Y]=X^2$ 的特征限制。 |
| [03 恢复输入空间](articles/Lie_application03.md) | [Small](Commutators/Small.lean) · [Recovery](Commutators/Recovery.lean) | `alt_three` 展开三次交替式。二阶、特征非三且 $C_3\ne0$ 时，`recover_span` 证明 $X$ 属于输入张成空间当且仅当 $3\operatorname{tr}(C_3X)=2\operatorname{tr}(C_3)\operatorname{tr}(X)$。 |
| [04 秩与子空间](articles/Lie_application04.md) | [Rank](Commutators/Rank.lean) · [Joint](Commutators/Joint.lean) | `rank_span` 证明 $d\le 2^{l-1}\operatorname{rank}X$。`joint_rank` 对任意非零子空间同时给出公共像与公共核的界，详见下文。 |
| [05 共轭与谱](articles/Lie_application05.md) | [Trace](Commutators/Trace.lean) · [Spectrum](Commutators/Spectrum.lean) | `conjugation_sign` 证明当 $d$ 在底域中非零时，共同倍数只能是 $(-1)^{l-1}$。`jordan_layers` 在特征零、偶次且反交换时证明 $\lambda,-\lambda$ 两侧每一层广义特征空间维数相等。 |
| [06 不可约与补全](articles/Lie_application06.md) | [Spectrum](Commutators/Spectrum.lean) · [Completion](Commutators/Completion.lean) | `irreducible_of_no_zero_subsum` 证明偶次谱无非空零和真子多重集时不可约。`completion_iff` 用迹配对给出偶次补全的充要条件。代码把自由输入放在首位，移动到末位只差排列符号。 |
| [07 交换子空间的维数](articles/Lie_application07.md) | [Small](Commutators/Small.lean) · [Pair](Commutators/Pair.lean) · [Classification](Commutators/Classification.lean) · [Directions](Commutators/Directions.lean) | `alt_four` 与 `pair_front` 处理配对展开。特征零下，`brackets_upper` 给出任意 $l$ 的上界构造，`minimum_small` 证明 $2\le l\le5$ 且 $C_l$ 可逆时跨所有正阶数的最小维数。 |
| [08 循环点列](articles/Lie_application08.md) | [Cubics](Commutators/Cubics.lean) · [Shifts](Commutators/Shifts.lean) · [Windows](Commutators/Windows.lean) · [Successor](Commutators/Successor.lean) | `cubic_two` 与 `cubic_three` 验证同一组三次方程的两种有理解。`solution_shift_iff` 给出任意置换加权移位的精确窗口条件。`obstructed` 在无限域构造特定超平面乘积系统，使 $s(N+1-m)>(l-1)N$ 时不存在相应长度的非零点列。 |
| [09 循环分块](articles/Lie_application09.md) | [Lengths](Commutators/Lengths.lean) · [Grading](Commutators/Grading.lean) · [Paths](Commutators/Paths.lean) · [Ten](Commutators/Ten.lean) · [Blocks](Commutators/Blocks.lean) | `size_shift`、`block_size`、`full_after`、`eventual_period` 给出块大小限制、块维数、张满性的传播和稳定界。`Ten.six` 和 `Ten.all_lengths` 核验十阶构造。`Blocks.bound` 在维数不等式假设下完成分拆上界。 |
| [10 正特征分类](articles/Lie_application10.md) | [Weyl](Commutators/Weyl.lean) · [Reduction](Commutators/Reduction.lean) · [Classification](Commutators/Classification.lean) · [Directions](Commutators/Directions.lean) | `brackets_one_iff` 给出两两交换子空间恰为一维时的完整正特征判据。`line_singular` 处理特征零下的一维障碍。 |

## 二元关系的完整阶数判据

写 $F=aA^2+bAB+cBA+eB^2$，记 $D=ae-bc$，$T=\begin{pmatrix}c&e\\-a&-b\end{pmatrix}$。假设四个系数不全为零且 $d>0$。[Singular](Commutators/Singular.lean) 的 `binary_iff` 把此前分开的分支合在一起，对任意域都成立。

| 条件 | 存在 $F=0$ 且 $[A,B]$ 可逆的 $d$ 阶解 |
| --- | --- |
| $D=0$ | 当且仅当 $b=c$ 且 $d$ 为偶数 |
| $D\ne 0$ | 当且仅当 $T$ 非标量且 $T^d$ 为标量矩阵 |

[WordTrace](Commutators/WordTrace.lean) 的 `binary_word_trace` 处理 $D\ne0$。如果 $T^m$ 非标量，则每个长为 $m$ 的词都无迹。证明在代数闭包中分开处理重根与不同根，再把迹等式拉回原域。`independent_four` 将第一篇末尾四个二次式的线性无关性结论推广到任意域。

[Units](Commutators/Units.lean) 处理研究稿 02 第五节。对非零含幺结合 $k$-代数 $R$，下列三件事等价。

- 有 $X^2=0$ 且 $[X,Y]$ 可逆的元素对。
- 存在保持单位元的嵌入 $M_2(k)\hookrightarrow R$。
- 存在 $k$-代数 $S$ 使 $R\simeq M_2(S)$。

`normalize_pair` 保留 $X$ 并构造 $Z^2=0$、$XZ+ZX=1$ 的 $Z$。`full_units` 验证四个矩阵单位的乘法表。这里取 $S$ 为四个矩阵单位的公共中心化子，`matrix_decomposition` 给出代数同构，`assemble_blocks` 和 `blocks_assemble` 逐向验证互逆性。两个等价命题分别是 `square_embedding`、`square_blocks`。

### 在同一关系下考察第二个二次式

再给定 $G=fA^2+gAB+hBA+iB^2$。令 $Q,R$ 分别是 $F,G$ 代入交换变量后的二次型。记 $K_F,K_G$ 为两者的有序系数矩阵。底域取代数闭特征零域。

1. 若存在 $Q(x,y)=0$ 但 $R(x,y)\ne0$ 的点，[Values](Commutators/Values.lean) 的 `all_squares` 给出了使 $G$ 等于任意指定矩阵的平方的解。
2. 若不存在这样的点，[Observable](Commutators/Observable.lean) 的 `observable_iff` 对每一对满足 $F=0$ 的矩阵证明，$G$ 可逆等价于以下三项同时成立。普通交换子可逆，$K_G$ 不是 $K_F$ 的常数倍，两个系数矩阵的行列式不同时为零。
3. `observable_binary` 把第二项中的普通交换子可逆性换成上表的条件，给出不再量化矩阵的存在判据。`anticommutator_binary` 取 $G=AB+BA$。
4. [Divisibility](Commutators/Divisibility.lean) 的 `scalar_dvd` 在二元多项式环里证明 $Q\mid R^2$ 当且仅当不存在第一项的点。只要求底域代数闭。若不整除，则 `diagonal_values`、`charpoly_values` 和 `rank_values` 分别给出任意对角矩阵、指定特征值多重集、从零到 $d$ 的每个秩。
5. [Identity](Commutators/Identity.lean) 的 `observable_identity` 处理 $G=I_d$。当 $Q\nmid R^2$ 时总能取到。当 $Q\mid R^2$ 时充要条件为 $ae-bc=0$、$b=c$、$g=h$、$fi-gh\ne0$ 且 $d$ 偶。前两项也可写成 $\det K_F=0$ 且 $Q$ 的判别式为零，因为 $(b+c)^2-4ae=(b-c)^2-4(ae-bc)$。

其中 `mixed_iff` 在任意域证明了 $X^2=0$ 时，$\mu XY+\nu YX$ 可逆当且仅当 $\mu\nu\ne0$ 且 $[X,Y]$ 可逆。`mixed_det` 另给出行列式的乘积分解。`mixed_scalar` 进一步证明，在 $X^2=0$ 下，指定非零标量矩阵能取到当且仅当 $\mu=\nu\ne0$ 且 $d$ 为偶数。

## 谱图与带权迹

[Graph](Commutators/Graph.lean) 在 $C_l$ 已写成对角矩阵且对角元两两不同的基下工作。`Graph.projector` 由插值构造谱投影。`Graph.algebra_eq` 和 `Graph.algebra_dim` 给出生成代数的全部允许位置及其维数。`Graph.invariant_iff` 将共同不变子空间与对出边封闭的顶点集对应起来，`Graph.irreducible_iff` 据此证明不可约等价于强连通。`Graph.word_paths_dim` 和 `Graph.no_loop` 对固定长度成立，无须简单谱假设。

[Weights](Commutators/Weights.lean) 中的投影取在整个广义特征空间上。`spectral_weight` 给出带权迹恒等式。`edge_factors` 证明若若干算子 $X\mapsto CX-qXC$ 的复合消去一个生成元，每个非零块的源、目标特征值 $t,r$ 都满足某个因子的 $r=qt$。

[Phase](Commutators/Phase.lean) 的 `phase_sign` 在非零有限维复空间上证明，若 $C_l$ 可逆且所有非零块的谱比相位一致，该相位就是 $(-1)^{l-1}$。`reciprocal_obstruction` 排除了偶次情形下全部输入都满足 $2C^2A_i-5CA_iC+2A_iC^2=0$ 的可能。

## 转置与反序

[Joint](Commutators/Joint.lean) 的 `transpose_exact` 和 [Adjoint](Commutators/Adjoint.lean) 的 `adjoint_alt` 给出精确符号。若 $A_i^tD=D\sum_jP_{ij}A_j$，则
$$
C_l^tD=(-1)^{\binom l2}\det(P)DC_l.
$$
这里 $P$ 按行记录每个生成元的像。$D$ 可逆时，`adjoint_charpoly` 给出相应特征多项式等式。对称输入且 $C_l$ 可逆时，特征非二、$l\equiv2,3\pmod4$ 可用 `symmetric_even` 推出 $d$ 偶。特征二只需 $l\ge2$，`symmetric_rank_two` 即使在奇异情形下也保证秩为偶数。`reverse_relation` 给出任意次数的反序关系。

## 延拓点列时的两道检验

[Successor](Commutators/Successor.lean) 用 $m+1$ 表示关系次数。给定前 $m$ 个点，`contraction` 是新点需要满足的线性方程组 $M$。`infinite_points` 在任意域、$s<l$ 时从任意非零初段延拓出无限点列，只保证方程成立。若还要求新点避开超平面 $\ker H$，可归一化为 $H(v)=1$。`successor_iff` 证明可行性等价于 $M$ 限制到 $\ker H$ 后秩不变。`successor_dimension` 算出归一化解的平移方向空间维数为 $l-1-\operatorname{rank} M$。

若系数空间对位置轮换稳定，且各步方程核恰为一维，`cyclic_period` 证明点列在射影意义下经过 $m+1$ 步回到原点。`return_bound` 证明连续 $l$ 点线性无关时，任何正返回时间都至少为 $l$。因此这一类解不可能同时满足次数小于 $l$ 和独立性窗口条件。

## 一维交换子空间的幂零障碍

[Nilpotent](Commutators/Nilpotent.lean) 中 `central_nil` 在普通交换子的稳定像上限制两个输入。若交换子与它们都交换，在稳定像上就能把单位元表示成交换子，取迹推出稳定像维数为零。结合 `split_line` 的消元得到 `line_nilpotent`。特征零、$l\ge4$ 时，若普通交换子全在同一条直线上，则 $C_l$ 幂零。因此 `nonnil_two` 的下界二只需假设非幂零。

## 三条证明路线

### 第四篇的两个秩界

设 $U$ 是输入张成空间的非零子空间。若每个 $X\in U$ 的像都包含在 $I$ 中，而且都在 $N$ 上消失，则

$$
\operatorname{rank}C_l\le 2^{l-\dim U}\min(\dim I,d-\dim N).
$$

`rank_bound` 先把不受像限制的输入下标组成集合 $S$。从右往左展开时，剩余下标的每个子集只贡献一个像空间，故至多要计入 $2^{|S|}$ 项。`transpose_sign` 和 `kernel_bound` 经转置、对偶消灭子得到另一侧。`joint_rank` 取适配 $U$ 的生成元，把这两个估计合并。取 $I$ 为像之和、$N$ 为核之交就得到原文形式。此处不要求 $C_l$ 可逆。

### 第九篇的十阶算例

[Ten](Commutators/Ten.lean) 的 `edges` 按行记录每个矩阵中值为一的列，`none` 表示全零行。[Paths](Commutators/Paths.lean) 的 `signed_eq` 和 `walk_eq` 先证明递归算法确实计算交替式和有序乘积。然后 `Ten.certificate` 逐项核验结果，`Ten.value` 得到

$$
C_6=\operatorname{diag}(1,1,1,-1,-1,-1,3,-3,3,-3).
$$

`Ten.route` 为允许的每个矩阵单位指定一个词。`Ten.units_mem` 验证这些词的值，`Ten.six` 得到 $W_6=B_0$。特征零下 $C_6$ 可逆，`Ten.all_lengths` 推出 $m\ge6$ 时 $W_m=B_m$。`Ten.dimensions` 给出 $h_0=22,h_1=18,\dim W_{32}=14$。

`Blocks.exhaustive` 证明正整数有序分拆没有遗漏。`Blocks.distinct` 和 `Blocks.table` 核验和为 $4,\ldots,10$ 且循环移动六位保持不变的列表各有 $8,12,19,29,54,94,178$ 个，共 394 个。**`Blocks.bound` 以 $h_0+s h_m\le6h_1$ 为假设。** 它验证这个不等式对 $s$ 的限制。`Blocks.witness` 只证明指定分拆满足该不等式，不能单独证明一般系数有解。

### 第十篇的一维分类

令 $a=\lfloor l/2\rfloor$，取 $l\ge4,d>0$。特征 $p>0$ 时，`brackets_one_iff` 的右端是

$$
a<p\quad\text{且}\quad p^a\mid d.
$$

`brackets_pos` 排除了可逆交替式下所有普通交换子都为零的情形。`line_necessary` 逐对消元，并利用 `common_bracket_dvd` 得到整除性。后者通过 `weyl_dvd` 对核及商空间递推。反方向由 `line_iff` 中的张量积构造给出，最后 `brackets_le_one` 把共线条件改写成子空间维数。

## 仍待形式化

下表列出文章与研究稿的主要缺口。各项的已验证范围以相应 Lean 声明为准。

| 部分 | 待完成的论证 |
| --- | --- |
| 文章 03、04 | 特征三时的恢复问题，秩界的一般最优性和取等结构 |
| 文章 05、06 | 从核维数到具体 Jordan 相似变换，简单因子和强连通分量的一一对应，图周期与最大次数周期 |
| 文章 07 | $6\le l\le15$ 时的下界 $\lfloor l/2\rfloor$。已有非幂零下界二和任意输入个数的上界构造 |
| 文章 08、09 | Zariski 一般系数下的存在性、一般纤维与轨道维数、微分满秩、从不可约输入到循环分块的归约 |
| 研究稿 02 | 通用代数、中心与纤维、一般结合代数上的分类和所有次数的精确词空间维数 |
| 研究稿 03、04 | 周期点计数、固定阶数的一般系数定理、精确稳定周期及其几何应用 |
| 研究稿 05、06 | 按位置截断后的系数秩检验、图周期、Jacobi 下界和补全算例的其余论证 |
| 第二个二次式 | $Q\mid R^2$ 时完整的秩和特征多项式分类、幂迹逆问题 |

公理依赖检查不能判定题意翻译是否准确，也不涉及文献原创性。核对假设时以链接中的 Lean 命题为准。
