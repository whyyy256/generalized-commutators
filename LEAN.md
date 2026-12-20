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
| [08 循环点列](articles/Lie_application08.md) | [Cubics](Commutators/Cubics.lean) · [Shifts](Commutators/Shifts.lean) · [Windows](Commutators/Windows.lean) | `cubic_two` 与 `cubic_three` 验证同一组三次方程的两种有理解。`solution_shift_iff` 给出任意置换加权移位的精确窗口条件。`obstructed` 在无限域构造特定超平面乘积系统，使 $s(N+1-m)>(l-1)N$ 时不存在相应长度的非零点列。 |
| [09 循环分块](articles/Lie_application09.md) | [Lengths](Commutators/Lengths.lean) · [Grading](Commutators/Grading.lean) · [Paths](Commutators/Paths.lean) · [Ten](Commutators/Ten.lean) · [Blocks](Commutators/Blocks.lean) | `size_shift`、`block_size`、`full_after`、`eventual_period` 给出块大小限制、块维数、张满性的传播和稳定界。`Ten.six` 和 `Ten.all_lengths` 核验十阶构造。`Blocks.bound` 在维数不等式假设下完成分拆上界。 |
| [10 正特征分类](articles/Lie_application10.md) | [Weyl](Commutators/Weyl.lean) · [Reduction](Commutators/Reduction.lean) · [Classification](Commutators/Classification.lean) · [Directions](Commutators/Directions.lean) | `brackets_one_iff` 给出两两交换子空间恰为一维时的完整正特征判据。`line_singular` 处理特征零下的一维障碍。 |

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

- 第四篇秩界的普遍最优性构造，以及第五、六篇关于相位、Jordan 标准形、图与最大周期的其余推论。
- 第七篇在 $6\le l\le15$ 时的最小维数下界，以及以非幂零替代可逆的加强。当前 `brackets_two` 只给出特征零、$l\ge4$、可逆条件下的统一下界二。
- 第八篇由特定点列和方程过渡到 Zariski 一般系数的论证，以及其他阶数的完整存在性结论。
- 第九篇一般系数的维数定理、微分满秩与轨道维数论证，以及从一般不可约输入到全部循环分块的归约。现有形式化分开处理固定输入的线性代数、具体构造和条件性的整数枚举。

公理依赖检查不能判定题意翻译是否准确，也不涉及文献原创性。核对假设时以链接中的 Lean 命题为准。
