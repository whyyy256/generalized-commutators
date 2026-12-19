---
title: 若用交换子自己作共轭
categories: [metaphysica]
---

在第一篇中，从 $XY=\omega YX$ 出发，当 $[X,Y]$ 可逆时，我们找到了一个矩阵 $G=Y^{-1}X$，使得

$$GXG^{-1}=\omega X,\qquad GYG^{-1}=\omega Y.$$

事后再看，这里有一个现成的可逆矩阵 $[X,Y]$。何必还要另找一个 $G$？

试一下就知道了。记 $C=[X,Y]=(\omega-1)YX$，则

$$CXC^{-1}=\omega^{-1}X,\qquad CYC^{-1}=\omega Y.$$

这是因为用 $YX$ 作共轭时，先用 $X$ 共轭，保持 $X$ 并把 $Y$ 变成 $\omega Y$，再用 $Y$ 共轭，保持 $Y$ 并把 $X$ 变成 $\omega^{-1}X$。两个倍数正好互为倒数。若想让它们相等，在复数域上只能取 $\omega=-1$。

这是两个矩阵才有的巧合吗？

## 一、四次单位根行不行？

本篇除特别说明外均在复数域上工作，$l\ge2$。设 $C=S_l(A_1,\ldots,A_l)$ 可逆。考虑以下 $l$ 条 $l+1$ 次齐次方程

$$CA_i=qA_iC,\qquad i=1,\ldots,l.$$

把每个 $A_i$ 都用 $C$ 作一次共轭，再代入交替式。一方面得到 $CCC^{-1}=C$，另一方面，每个乘积都多出 $l$ 个 $q$，故

$$C=q^lC.$$

所以 $q^l=1$。若 $l=4$，看起来除了 $1,-1$，还可以取 $i,-i$。

不过，这个计算对任何 $l$ 次齐次多项式都一样。到现在为止，我们还没有用过排列的符号。

## 二、同一个式子，展开两次

记

$$D_i=(-1)^{i-1}S_{l-1}(A_1,\ldots,\widehat{A_i},\ldots,A_l),$$

帽子表示略去这一项。把交替式中以 $A_i$ 开头的项放在一起，得到

$$C=\sum_i A_iD_i.$$

若改把以 $A_i$ 结尾的项放在一起，只要将 $A_i$ 挪过 $l-1$ 个位置，便得到

$$C=\epsilon\sum_iD_iA_i,\qquad\epsilon=(-1)^{l-1}.$$

当 $l$ 是偶数时，取迹便得 $\operatorname{tr}C=0$。若再用这个等式去算 $q$，多半只会得到 $0=0$。

有一个办法可以确保我们取到一个非零的迹。先乘以 $C^{-1}$。

**定理 1**　设 $A_i$ 为 $d$ 阶复矩阵，$C$ 可逆。若 $CA_i=qA_iC$ 对全部 $i$ 成立，则

$$\boxed{q=(-1)^{l-1}.}$$

**证明**　若 $q=0$，左乘 $C^{-1}$ 就会得到所有 $A_i=0$，矛盾。故 $q\ne0$，且 $C^{-1}A_i=q^{-1}A_iC^{-1}$。于是

$$\begin{aligned}
d&=\operatorname{tr}(C^{-1}C)\\
 &=\sum_i\operatorname{tr}(C^{-1}A_iD_i)\\
 &=q^{-1}\operatorname{tr}\left(C^{-1}\sum_iD_iA_i\right)\\
 &=q^{-1}\epsilon d.
\end{aligned}$$

约去 $d$ 即可。证毕。

因此刚才的四元问题只剩下 $-1$。连 $1$ 也不行。

刚才用的是 $C^{-1}A_i=q^{-1}A_iC^{-1}$。反复使用这个等式或 $CA_i=qA_iC$，便有 $C^{j-1}A_i=q^{j-1}A_iC^{j-1}$。于是
$$\begin{aligned}
\operatorname{tr}(C^j)
&=\sum_i\operatorname{tr}(C^{j-1}A_iD_i)\\
&=q^{j-1}\sum_i\operatorname{tr}(C^{j-1}D_iA_i)\\
&=\epsilon q^{j-1}\operatorname{tr}(C^j).
\end{aligned}$$
移项便得

$$\boxed{(1-\epsilon q^{j-1})\operatorname{tr}(C^j)=0.}$$

可逆时 $j$ 可以是任意整数。最有用的一次取值恰好是 $j=0$。在正特征时，最后能不能约去 $d$ 就要另作检查。

## 三、两个符号能不能都取到？

把 $l$ 个基向量排成一圈。矩阵 $A_i$ 只把 $e_i$ 送到下一个基向量，别的基向量一概送到零。

从 $e_i$ 出发，在交替式的 $l!$ 个乘积中，恰好只有一个乘积能走完一圈。故 $C$ 是对角矩阵，每个对角元都是 $1$ 或 $-1$。换一个相邻的起点，存活的排列循环移动一位，符号便乘以 $\epsilon$。

因此 $CA_i=\epsilon A_iC$，两个符号都有例子。

奇数时，$C$ 与全部输入交换。如果这些输入生成整个矩阵代数，$C$ 就只能是标量矩阵。因为和各个 $E_{ii}$ 交换使它只能是对角矩阵，再和各 $E_{ij}$ 交换使对角元两两相等。

偶数时，$C$ 与全部输入反交换。于是 $C^2$ 与它们交换，而且任意奇数个输入的乘积，经 $C$ 共轭以后都变号，迹必为零。

能不能把这里的前提“与全部输入反交换”去掉？

只须在刚才的偶数圈上把 $A_1$ 换成 $A_1+I$。交替式不变，因为插入 $I$ 的 $l$ 个位置正负相消。可是 $A_1+I$ 的迹已经变为 $d$。

可见，即使将整个 $C$ 原封不动地交给我们，也不能断定输入无迹。刚才写下的那 $l$ 条方程确实起了作用。

## 四、迹看不见 Jordan 块，怎么办？

仍设 $l$ 偶，$C$ 可逆，$CA_i=-A_iC$。

若有一个 $A_i$ 可逆，立即得到 $A_i^{-1}CA_i=-C$。可是在刚才的圈上，每个 $A_i$ 的秩都只有一。

另一方面，上一节的迹公式告诉我们 $C$ 的奇次幂全都无迹。这样可以知道 $\lambda$ 和 $-\lambda$ 的代数重数相同，却分不清一个二阶 Jordan 块和两个一阶 Jordan 块。

想知道块长，不妨把取迹的空间换小一点。

记 $K_{\lambda,h}=\ker(C-\lambda I)^h$。由

$$(C+\lambda I)A_i=-A_i(C-\lambda I)$$

可知每个 $A_i$ 都把 $K_{\lambda,h}$ 送到 $K_{-\lambda,h}$，反过来也一样。故它们的直和是共同不变子空间。当 $\lambda\ne0$ 时，$\lambda$ 和 $-\lambda$ 不同，两核相交为零。在这个直和上，$C$ 仍是限制后的偶次交替式。在第一块 $C=\lambda I+N$ 且 $N^h=0$，第二块类似。幂零部分的迹为零，故取迹便有

$$0=\lambda\dim K_{\lambda,h}-\lambda\dim K_{-\lambda,h}.$$

因为 $\lambda\ne0$，两边维数相同。这对每个 $h$ 都成立。

最后观察一个长度为 $s$ 的 Jordan 块。它对 $\dim K_{\lambda,h}$ 的贡献是 $\min(s,h)$，所以当 $h$ 从 $h-1$ 增加到 $h$ 时，恰好是那些长度至少为 $h$ 的块各贡献一维。

记 $k_h=\dim K_{\lambda,h}$，$k_0=0$。恰好长为 $h$ 的块数便是 $(k_h-k_{h-1})-(k_{h+1}-k_h)$。这个数在 $-\lambda$ 处一样，而将 Jordan 块乘以 $-1$ 只改变特征值，不改变块长（将链上的基向量交替变号即可）。这就证明了下述结论。

**定理 2**　在上述条件下，对每种块长，$\lambda$ 与 $-\lambda$ 处的 Jordan 块个数相同。特别地，

$$\boxed{C\sim-C,\qquad 2\mid d.}$$

原来，只要对每一层核分别取迹，就能把普通的迹所遗漏的块长逐一找回来。

## 五、若连倍数也各不相同

最后再试一组方程。设 $l$ 是偶数，要求

$$2C^2A_i-5CA_iC+2A_iC^2=0\qquad(1\le i\le l).$$

先假设 $C$ 可对角化。在特征基下，若某个 $A_i$ 把特征值 $\lambda$ 的方向送到 $\mu$ 的方向上有非零分量，就有

$$2\mu^2-5\mu\lambda+2\lambda^2=0,$$

即 $\mu/\lambda$ 等于 $2$ 或 $1/2$。走两步便能回来，似乎并无矛盾。

但这两个数有一个共同之处。它们都是正实数，因而 $\lambda,\mu$ 在复平面上指向同一方向。

在每个广义特征空间 $V_\lambda$ 上，让 $D$ 等于标量 $|\lambda|/\lambda$。于是 $D$ 与全部 $A_i$ 交换。这个论证对有 Jordan 块的情形也成立，因为在从 $V_\lambda$ 到 $V_\mu$ 的矩阵块上，左乘和右乘 $C$ 分别是 $\mu,\lambda$ 加两个彼此交换的幂零算子。令这两个幂零部分为 $L,R$，均满足 $L^d=R^d=0$。代入二次式得到 $cI+N$，其中 $c=2\mu^2-5\mu\lambda+2\lambda^2$，$N$ 是 $L,R$ 的无常数项多项式。$N^{2d}$ 的每一项至少有一个指数达到 $d$，故为零。若 $c\ne0$，有限几何级数 $c^{-1}\sum_{j=0}^{2d-1}(-N/c)^j$ 就是逆算子，该块只能为零。

现在一方面

$$\operatorname{tr}(DC)=\sum_\lambda|\lambda|\dim V_\lambda>0,$$

另一方面，用第二节的两次展开，

$$\operatorname{tr}(DC)=\sum_i\operatorname{tr}(DA_iD_i)
=\operatorname{tr}\left(D\sum_iD_iA_i\right)
=-\operatorname{tr}(DC).$$

矛盾。所以这组方程不允许 $C$ 可逆。

更一般地，若全部非零块所对应的 $\mu/\lambda$ 有同一相位 $\zeta$，即除以各自的绝对值后都等于 $\zeta$，则在从 $V_\lambda$ 到 $V_\mu$ 的非零块上，
$$\frac{|\mu|/\mu}{|\lambda|/\lambda}
=\frac{|\mu/\lambda|}{\mu/\lambda}=\zeta^{-1}.$$
所以 $DA_i=\zeta^{-1}A_iD$。把上面迹计算中的 $DA_i$ 换成 $\zeta^{-1}A_iD$，再循环移动 $A_i$，便有 $\operatorname{tr}(DC)=\epsilon\zeta^{-1}\operatorname{tr}(DC)$。左边严格为正，故 $\zeta=\epsilon$。

从第一节到这里，倍数已经可以大小不同。最初那个排列的正负号，仍然决定了它们共同的方向。
