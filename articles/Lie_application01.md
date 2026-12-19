---
date: 2025-11-24 23:08:22
title: 二次关系下矩阵交换子的可逆性
categories: [metaphysica]
---

最初我想证明这样一个命题。

设 $A,B\in M_n(\mathbb C)$ 满足

$$k_{11}A^2+k_{12}AB+k_{21}BA+k_{22}B^2=0,$$

其中 $(k_{12}+k_{21})^2\ne4k_{11}k_{22}$，则它们的交换子 $[A,B]=AB-BA$ 满足

$$\det[A,B]=0.$$

遗憾的是，这个命题并不成立。

例如取

$$A=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
B=\begin{pmatrix}0&1\\1&0\end{pmatrix},$$

则 $AB+BA=0$，然而

$$\det[A,B]=4.$$

不过，这个反例中有一件值得注意的事情。两个矩阵的迹恰好都是零。

这是一种巧合吗？

## 一、一个简单的引理

**引理**　设 $n$ 为正整数，$X,Y\in M_n(\mathbb C)$。若存在不同时为零的 $a,b\in\mathbb C$，使得

$$aXY=bYX,$$

则

$$\boxed{\det[X,Y]=0\quad\text{或}\quad
\operatorname{tr}X=\operatorname{tr}Y=0.}$$

**证明**　当 $a=b$ 时，由于 $a=b\ne0$，有 $XY=YX$，结论显然。

设 $a\ne b$。注意到

$$\begin{aligned}
(a-b)XY&=-b[X,Y],\\
(a-b)YX&=-a[X,Y].
\end{aligned}$$

假设 $[X,Y]$ 可逆，则 $XY,YX$ 中至少有一个可逆，从而 $X,Y$ 均可逆。于是

$$aX=bYXY^{-1},\qquad aY=bX^{-1}YX.$$

两边取迹，得到

$$(a-b)\operatorname{tr}X=(a-b)\operatorname{tr}Y=0.$$

由于 $a\ne b$，只能有 $\operatorname{tr}X=\operatorname{tr}Y=0$。证毕。

这个证明没有用到复数域的任何特殊性质，因而引理在任意域上都成立。

## 二、一般的二次关系

现在回到文章开头的问题。

**定理 1**　设 $n$ 为正整数，$A,B\in M_n(\mathbb C)$，$k_{11},k_{12},k_{21},k_{22}\in\mathbb C$。若

$$k_{11}A^2+k_{12}AB+k_{21}BA+k_{22}B^2=0,$$

且

$$\Delta=(k_{12}+k_{21})^2-4k_{11}k_{22}\ne0,$$

则

$$\boxed{\det[A,B]=0\quad\text{或}\quad
\operatorname{tr}A=\operatorname{tr}B=0.}$$

**证明**　考虑两个可交换的变元 $u,v$ 构成的二次型

$$Q(u,v)=k_{11}u^2+(k_{12}+k_{21})uv+k_{22}v^2.$$

在复数域上，可以将它分解为

$$Q(u,v)=(a_1u+b_1v)(a_2u+b_2v).$$

比较系数，得到

$$\begin{cases}
a_1a_2=k_{11},\\
a_1b_2+a_2b_1=k_{12}+k_{21},\\
b_1b_2=k_{22}.
\end{cases}$$

令

$$X=a_1A+b_1B,\qquad Y=a_2A+b_2B.$$

由于

$$(a_1b_2-a_2b_1)^2=\Delta\ne0,$$

这是一个可逆的线性换元。这里用到的等式可由
$$(a_1b_2+a_2b_1)^2-4(a_1a_2)(b_1b_2)=(a_1b_2-a_2b_1)^2$$
直接看出。

现在把 $u,v$ 换回 $A,B$。由于 $AB$ 和 $BA$ 未必相同，不能从因式分解直接断定 $XY=0$。不过，展开以后利用原二次关系，恰好有

$$\begin{aligned}
XY&=(a_1b_2-k_{12})AB+(a_2b_1-k_{21})BA\\
&=(a_1b_2-k_{12})[A,B],\\
YX&=(a_2b_1-k_{12})[A,B].
\end{aligned}$$

记

$$p=a_1b_2-k_{12},\qquad q=a_2b_1-k_{12}.$$

于是 $qXY=pYX$，且 $p-q=a_1b_2-a_2b_1\ne0$。由引理，

$$\det[X,Y]=0\quad\text{或}\quad
\operatorname{tr}X=\operatorname{tr}Y=0.$$

另一方面，展开 $[a_1A+b_1B,a_2A+b_2B]$，只有两个交叉项留下。它们的系数之差是 $a_1b_2-a_2b_1=p-q$，故

$$[X,Y]=(p-q)[A,B],$$

而

$$\begin{pmatrix}
\operatorname{tr}X\\
\operatorname{tr}Y
\end{pmatrix}
=
\begin{pmatrix}
a_1&b_1\\
a_2&b_2
\end{pmatrix}
\begin{pmatrix}
\operatorname{tr}A\\
\operatorname{tr}B
\end{pmatrix}.$$

由换元的可逆性，结论成立。证毕。

换用李代数的语言来说，在上述二次关系下，若交换子可逆，则 $A,B\in\mathfrak{sl}_n(\mathbb C)$。

## 三、为什么是迹？

再仔细看一下引理的证明。当 $[X,Y]$ 可逆时，我们实际上得到了比迹为零更强的结论。

此时 $X,Y$ 均可逆，故 $a,b$ 均不为零，且 $a\ne b$。令 $\omega=b/a$，则 $XY=\omega YX$，从而

$$Y^{-1}XY=\omega X,\qquad XYX^{-1}=\omega Y.$$

用 $Y^{-1}$ 作共轭，$X$ 变为 $\omega X$ 而 $Y$ 不变。用 $X$ 作共轭，$Y$ 变为 $\omega Y$ 而 $X$ 不变。把这两次共轭复合起来，就能同时改变两个矩阵。

**定理 2**　设 $n$ 为正整数，$A,B\in M_n(\mathbb C)$，$k_{11},k_{12},k_{21},k_{22}\in\mathbb C$。若

$$k_{11}A^2+k_{12}AB+k_{21}BA+k_{22}B^2=0,$$

且

$$(k_{12}+k_{21})^2\ne4k_{11}k_{22},\qquad \det[A,B]\ne0,$$

则存在 $G\in\mathrm{GL}_n(\mathbb C)$ 和 $\omega\in\mathbb C\setminus\{0,1\}$，使得

$$\boxed{GAG^{-1}=\omega A,\qquad GBG^{-1}=\omega B.}$$

对同一个 $\omega$，任取正整数 $m$ 和复系数的 $m$ 次齐次非交换多项式 $f$，都有

$$\omega^m\ne1\quad\Longrightarrow\quad
\operatorname{tr}f(A,B)=0.$$

**证明**　作定理 1 证明中的换元，则 $[X,Y]=(p-q)[A,B]$ 可逆，且 $qXY=pYX$。取 $\omega=p/q$，由本节开头的计算，令 $G=Y^{-1}X$，就有

$$GXG^{-1}=\omega X,\qquad GYG^{-1}=\omega Y.$$

由于 $A,B$ 都是 $X,Y$ 的线性组合，同一个 $G$ 也把 $A,B$ 分别变为 $\omega A,\omega B$。

现在任取一个由 $m$ 个 $A$ 或 $B$ 依次相乘得到的矩阵。共轭后，每个因子都多出一个 $\omega$，无论因子的次序如何，整个乘积就多出一个 $\omega^m$。对这些乘积作线性组合，便得到

$$Gf(A,B)G^{-1}=\omega^m f(A,B).$$

两边取迹，

$$(1-\omega^m)\operatorname{tr}f(A,B)=0.$$

证毕。

取 $m=1$，分别令 $f(x,y)=x$ 和 $f(x,y)=y$，就回到了定理 1。

再回到开头的反交换矩阵。如果 $AB=-BA$ 且 $[A,B]$ 可逆，可以直接取 $X=A,Y=B,\omega=-1$。于是任意奇数个 $A,B$ 的乘积，如 $A^3,A^2B,ABA,B^3$，迹都为零。

## 四、为什么会出现单位根？

上面我们一直在取迹。现在不妨取一次行列式。

由 $XY=\omega YX$ 得到

$$\det(XY)=\omega^n\det(YX).$$

若 $[X,Y]$ 可逆，则 $X,Y$ 均可逆，因而 $\omega^n=1$。

原来，这个看起来可以任意选取的复数 $\omega$，实际上只能是一个非平凡的 $n$ 次单位根。这也解释了为什么开头的反交换关系只有在偶数阶时才允许交换子可逆。

这个必要条件是否也充分？

**定理 3**　给定正整数 $n$ 和复数 $\omega$，存在 $X,Y\in M_n(\mathbb C)$ 满足

$$XY=\omega YX,\qquad \det[X,Y]\ne0$$

的充要条件是

$$\boxed{\omega^n=1,\qquad\omega\ne1.}$$

**证明**　必要性已经证明。反过来，设 $\omega^n=1$ 且 $\omega\ne1$。怎样构造这样的一对矩阵？

若 $Xv=\lambda v$，则

$$X(Yv)=\omega Y(Xv)=\omega\lambda Yv.$$

只要 $Yv\ne0$，它就是 $X$ 的一个对应于特征值 $\omega\lambda$ 的特征向量。于是可以让 $Y$ 循环移动基向量，让相应的特征值依次乘上 $\omega$。

具体地，在 $\mathbb C^n$ 的一组基 $e_0,\ldots,e_{n-1}$ 上定义

$$Xe_j=\omega^j e_j,\qquad Ye_j=e_{(j+1)\bmod n}.$$

对 $0\le j<n-1$ 有 $XYe_j=\omega^{j+1}e_{j+1}=\omega YXe_j$。对最后一个基向量，则 $XYe_{n-1}=e_0$，而 $\omega YXe_{n-1}=\omega^n e_0$。所以 $XY=\omega YX$。从 $e_{n-1}$ 回到 $e_0$ 的那一步，用到的恰好是 $\omega^n=1$。而 $X,Y$ 均可逆，故 $[X,Y]=(\omega-1)YX$ 可逆。证毕。

## 五、原命题究竟缺少什么条件？

回到定理 1 的证明。我们已经得到

$$XY=p[A,B],\qquad YX=q[A,B].$$

这里 $p+q=k_{21}-k_{12}$，而 $(p-q)^2=\Delta$。因此只需知道原来的系数，就能确定 $p,q$，至多相差一个次序。

对上面两个等式取行列式，利用 $\det(XY)=\det(YX)$，得到

$$(p^n-q^n)\det[A,B]=0.$$

至此，文章开头的问题已经有了一个完整的答案。

**定理 4**　给定正整数 $n$ 和复矩阵 $K=(k_{ij})\in M_2(\mathbb C)$，设

$$\Delta=(k_{12}+k_{21})^2-4k_{11}k_{22}\ne0.$$

任选 $\Delta$ 的一个平方根，令

$$p=\frac{k_{21}-k_{12}+\sqrt\Delta}{2},\qquad
q=\frac{k_{21}-k_{12}-\sqrt\Delta}{2}.$$

则以下三个命题等价。

1. 对任意 $A,B\in M_n(\mathbb C)$，若 $k_{11}A^2+k_{12}AB+k_{21}BA+k_{22}B^2=0$，则 $\det[A,B]=0$。
2. $p^n\ne q^n$。
3. 对任意满足 $\zeta^n=1$ 的 $\zeta\in\mathbb C$，都有 $\det(K+\zeta K^{\mathsf T})\ne0$。

**证明**　由本节开头的计算，第二条蕴含第一条。换一个平方根只会交换 $p,q$，不影响结论。

反过来，假设 $p^n=q^n$。由于 $p\ne q$，两者均非零，且 $\omega=p/q$ 为非平凡的 $n$ 次单位根。由定理 3，可以构造出 $X,Y$，使得 $qXY=pYX$ 且 $[X,Y]$ 可逆。

按定理 1 的方法分解二次型，选定两个因子的次序使 $a_1b_2-a_2b_1=\sqrt\Delta$，再由 $X,Y$ 反解出 $A,B$。为验证这对矩阵满足原关系，记

$$F(A,B)=k_{11}A^2+k_{12}AB+k_{21}BA+k_{22}B^2.$$

直接展开可见，对任意 $A,B$，无须预先假定 $F(A,B)=0$，都有

$$\begin{aligned}
XY&=F(A,B)+p[A,B],\\
YX&=F(A,B)+q[A,B].
\end{aligned}$$

因此

$$(q-p)F(A,B)=qXY-pYX=0.$$

由 $p\ne q$ 得 $F(A,B)=0$，而 $[A,B]=(p-q)^{-1}[X,Y]$ 可逆。这就证明了第一条与第二条等价。

最后验证第三条。由 $p+q=k_{21}-k_{12}$ 和 $(p-q)^2=\Delta$，
$$4pq=(k_{21}-k_{12})^2-\Delta=4\det K.$$
因此 $p^2+q^2=(k_{21}-k_{12})^2-2\det K$。将行列式按 $\zeta$ 的次数展开，
$$\begin{aligned}
\det(K+\zeta K^{\mathsf T})
&=(1+\zeta)^2 k_{11}k_{22}-(k_{12}+\zeta k_{21})(k_{21}+\zeta k_{12})\\
&=(1+\zeta^2)\det K-\zeta(k_{12}^2+k_{21}^2-2k_{11}k_{22})\\
&=(1+\zeta^2)pq-\zeta(p^2+q^2).
\end{aligned}$$
将最后一行因式分解，得到

$$\det(K+\zeta K^{\mathsf T})=(p-\zeta q)(q-\zeta p).$$

当 $\zeta$ 遍历所有 $n$ 次单位根时，$\zeta^{-1}$ 也遍历同一集合。于是右边对某个 $n$ 次单位根为零，当且仅当 $p^n=q^n$。第二条与第三条等价。证毕。

特别地，取 $\zeta=1$，就得到

$$\det(K+K^{\mathsf T})=-\Delta.$$

换句话说，我最初只检查了所有 $n$ 次单位根中的一个。

## 六、当判别式为零时

前面的换元依赖于二次型能够分解为两个线性无关的一次式。现在考虑 $\Delta=0$，仍假设系数矩阵 $K\ne0$。

若二次型 $Q$ 恒为零，则 $k_{11}=k_{22}=k_{12}+k_{21}=0$，原关系等价于 $[A,B]=0$。

否则，$Q$ 可以写成一个非零一次式的平方。取这个一次式作 $X$，再任选一个与它线性无关的一次式作 $Y$。在可交换的变元下，换元后的二次型是 $x^2$。换回矩阵时，$XY$ 与 $YX$ 的系数之和为零，故原关系可写成

$$X^2=c[X,Y].$$

和定理 1 中一样，$[X,Y]$ 与 $[A,B]$ 只差一个非零常数倍。

若 $c\ne0$，假设 $[X,Y]$ 可逆，则 $X$ 可逆。在等式两边各左乘、右乘一次 $X^{-1}$，得到

$$I=c(YX^{-1}-X^{-1}Y).$$

取迹得到 $n=0$，矛盾。

若 $c=0$，则 $X^2=0$。由 $\operatorname{im}X\subseteq\ker X$，有

$$\operatorname{rank}[X,Y]
\le2\operatorname{rank}X
\le2\left\lfloor\frac n2\right\rfloor.$$

因此奇数阶时交换子必不可逆。偶数阶时，考虑

$$X=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&0\\1&0\end{pmatrix}.$$

此时

$$X^2=0,\qquad [X,Y]=
\begin{pmatrix}1&0\\0&-1\end{pmatrix}.$$

重复作直和即可得到任意偶数阶的例子。

## 七、逆否命题与线性无关性

最后，换一个角度来理解上述结论。

假设已经知道 $[A,B]$ 可逆，那么 $A,B$ 之间可以存在怎样的二次关系？

先考虑对称的二次关系

$$aA^2+b(AB+BA)+cB^2=0,$$

其中 $a,b,c$ 不全为零。若判别式非零，则定理 1 证明中的 $p+q=k_{21}-k_{12}=0$，故换元后得到 $XY+YX=0$。

若判别式为零，则二次型是一个一次式的平方。由于 $AB$ 和 $BA$ 的系数相同，这个平方在换回矩阵以后仍然成立，原关系就化为 $X^2=0$。

前面的讨论表明，这两种关系都只有在偶数阶时才允许交换子可逆。前一种的 $\omega=-1$，由定理 3 必须有 $(-1)^n=1$。后一种由第六节的秩估计得到同样的结论。也就是说，在奇数阶时，若 $A^2,AB+BA,B^2$ 线性相关，则 $[A,B]$ 不可逆。取逆否命题，立即得到下面的结论。

**定理 5**　设 $n$ 为正奇数，$A,B\in M_n(\mathbb C)$。若 $\det[A,B]\ne0$，则三个矩阵

$$\boxed{A^2,AB+BA,B^2}$$

在 $\mathbb C$ 上线性无关。等价地，

$$\dim_{\mathbb C}\operatorname{span}_{\mathbb C}
\{(sA+tB)^2:s,t\in\mathbb C\}=3.$$

事实上，由

$$(sA+tB)^2=s^2A^2+st(AB+BA)+t^2B^2$$

可知，这些平方张成的空间至多是三维的。反过来，取 $A^2,B^2$ 和 $(A+B)^2$，就能把右边的三个矩阵都表出来。因此上述两个说法等价。

如果把 $AB+BA$ 拆开，四个矩阵是否仍然线性无关？定理 3 给出的三阶例子说明未必如此。取三次本原单位根 $\omega$，按循环移位的构造令 $A=X,B=Y$。此时 $[A,B]$ 可逆，而 $AB-\omega BA=0$。

不过，这对矩阵的迹又恰好都是零。于是我们回到了文章开头的观察。

**推论**　设 $n$ 为正奇数，$A,B\in M_n(\mathbb C)$。若

$$\det[A,B]\ne0,\qquad
(\operatorname{tr}A,\operatorname{tr}B)\ne(0,0),$$

则四个矩阵

$$\boxed{A^2,AB,BA,B^2}$$

在 $\mathbb C$ 上线性无关。

**证明**　假设这四个矩阵线性相关，就存在不全为零的复数 $k_{11},k_{12},k_{21},k_{22}$，使得

$$k_{11}A^2+k_{12}AB+k_{21}BA+k_{22}B^2=0.$$

若 $(k_{12}+k_{21})^2\ne4k_{11}k_{22}$，由定理 1 及交换子的可逆性，$A,B$ 的迹必同时为零，与假设矛盾。

若 $(k_{12}+k_{21})^2=4k_{11}k_{22}$，由第六节的讨论，奇数阶时交换子必不可逆，也与假设矛盾。证毕。

于是，最初那个关于行列式的问题，最后变成了一个关于线性无关性的问题。
