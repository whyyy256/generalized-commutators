# 推广交换子与非交换齐次矩阵方程组

若一组矩阵满足若干条齐次关系，而它们的推广交换子可逆，我们能从中反推出什么？

设 $A_1,\ldots,A_l$ 是同阶方阵。把乘法的所有次序按排列符号相加，得到

$$
C_l=\sum_{\sigma\in S_l}\operatorname{sgn}(\sigma)
A_{\sigma(1)}\cdots A_{\sigma(l)}.
$$

当 $l=2$ 时，这就是普通交换子。让变量数 $l$、次数 $m$ 和方程数 $s$ 独立变化，可以追问可逆性如何限制输入的秩、迹、共同不变子空间，以及哪些阶数允许矩阵解。

## 阅读路线

从[第一篇的反例](articles/Lie_application01.md)开始，或查看[十篇文章与推导索引](articles/README.md)。下载仓库后，可在浏览器打开 [HTML 合订本](articles/Lie_commutators.html) 离线阅读。第九篇带有可调节方程次数的算例。

- 想从交换子反推矩阵的性质，可从[第三篇](articles/Lie_application03.md)读到[第七篇](articles/Lie_application07.md)。
- 关心一般系数下的解，可先读[第八篇的循环点列](articles/Lie_application08.md)，再看[第九篇的循环分块](articles/Lie_application09.md)。
- 关心底域的特征，可对照[第二篇](articles/Lie_application02.md)和[第十篇](articles/Lie_application10.md)。

## 研究稿与计算验证

根目录的研究稿与文章分别编号。下表按研究稿编号排列。

| 研究稿 | 验证程序 |
| --- | --- |
| [二次关系与射影周期](Lie_application02.md) | [check_period.py](check_period.py) |
| [多元高次关系](Lie_application03.md) | [check_higher.py](check_higher.py) |
| [变量数、次数与方程数](Lie_application04.md) | [check_lms.py](check_lms.py) |
| [推广交换子的约束](Lie_application05.md) | [check_commutator.py](check_commutator.py) |
| [谱、补全与维数](Lie_application06.md) | [check_spectrum.py](check_spectrum.py) |

在仓库根目录用 Python 3.10 或更新版本运行。五个脚本只依赖标准库，用于复核有限算例。一般结论的证明见正文与补证。

```sh
for script in check_*.py; do
    python3 -B "$script" || exit 1
done
```

[文献核查记录](Lie_originality_review.md)按研究稿编号列出相关文献和待核实之处，并附[检索词](Lie_originality_queries.txt)。未检索到相同结果不能证明首创。
