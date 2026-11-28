# A220119 的五变量常数项

对每个自然数 $n$，令 $w_k=\binom nk^2\binom{n+k}n$。Chapoton 的公式是

$$
\operatorname{CT}_{a,b,c,d,e}\!\left[\left(
\frac{(1+c)(1+c+d)(1+a)(1+a+c+d+e)(1+a+b)(1+a+b+c+d+e)}
     {abcde}
\right)^n\right]
=
\sum_{j=0}^n\sum_{k=0}^n w_jw_k\binom{j+k}n .
$$

本项目以整数为系数，在五层独立的 Laurent 多项式环中证明了这个等式。主定理是 `A220119Second.chapoton`。证明只用有限二项式恒等式。下文约定超出范围的二项式系数为零。

## 五次取系数

写 $X=1+a$、$Y=1+c$、$U=Y+d$、$S=a+U+e$。分子为 $P=XYUS(X+b)(S+b)$。分母令每个变量的指数平移 $-n$，于是左边等于 $[a^nb^nc^nd^ne^n]P^n$。

在 $(X+b)^n$ 选 $j$ 个 $b$，在 $(S+b)^n$ 选 $n-j$ 个，留下 $\binom nj^2X^{n-j}S^j$。乘回 $X^nY^nU^nS^n$，从 $S^{n+j}$ 取 $e^n$，得到 $w_jX^{2n-j}Y^nU^n(a+U)^j$。

在 $(a+U)^j$ 中选 $k$ 个 $U$，有 $0\le k\le j\le n$。从 $Y^n(Y+d)^{n+k}$ 取 $d^n$ 得到 $\binom{n+k}nY^{n+k}$，再取 $c^n$ 给出第二个 $\binom{n+k}n$。最后从 $a^{j-k}X^{2n-j}$ 取 $a^n$，得到 $\binom{2n-j}{n-j+k}=\binom{2n-j}{n-k}$。所以常数项是 $\sum_{j=0}^n w_j L_{n,j}$，其中

$$
L_{n,j}=\sum_{k=0}^j\binom jk\binom{n+k}n^2\binom{2n-j}{n-k},
\qquad
R_{n,j}=\sum_{k=0}^n w_k\binom{j+k}n .
$$

## 有限二项式证明

固定 $n$。把 $L_{n,j}$ 和 $R_{n,j}$ 都写成 $\sum_r\binom jr$ 乘上一个与 $j$ 无关的系数。使用的两个恒等式为 Vandermonde 卷积和嵌套选取公式

$$
\sum_h\binom xh\binom y{t-h}=\binom{x+y}t,\qquad
\binom xk\binom kr=\binom xr\binom{x-r}{k-r}\quad(0\le r\le k).
$$

先定义
$$
A_r=\sum_{i=0}^r\binom ri\binom ni\binom{n+i}r .
$$
在 $\sum_{r=0}^k\binom kr A_r$ 中交换 $r,i$ 的次序，令 $r=i+h$。内层变为 $\sum_h\binom{k-i}h\binom{n+i}{i+h}=\binom{n+k}k$，外层为 $\sum_i\binom ki\binom ni=\binom{n+k}k$。因此
$$
\binom{n+k}n^2=\sum_{r=0}^k\binom kr A_r .
$$
把它代入 $L_{n,j}$，用嵌套选取公式消去 $\binom jk\binom kr$，再对 $k-r$ 作 Vandermonde 卷积，得到
$$
L_{n,j}=\sum_{r=0}^j\binom jr\binom{2n-r}{n-r}A_r .
$$

另一边，对 $\binom{j+k}n$ 作 Vandermonde 卷积，得到
$$
R_{n,j}=\sum_{r=0}^j\binom jr H_r,\qquad
H_r=\sum_{k=0}^n w_k\binom k{n-r}.
$$
令 $k=n-r+h$。嵌套选取公式给出
$$
H_r=\binom nr\sum_{h=0}^r
   \binom rh\binom n{r-h}\binom{2n-r+h}n .
$$

剩下证明 $\binom{2n-r}{n-r}A_r=H_r$。分别展开 $A_r$ 中的 $\binom{n+i}r$ 和 $H_r$ 中的 $\binom{2n-r+h}n$，以 $p$ 表示从 $i$ 或 $h$ 个元素中选取的数目。交换两重有限和后，分别用
$\sum_{s=0}^{r-p}\binom{r-p}s\binom n{p+s}=\binom{n+r-p}r$ 和
$\sum_{s=0}^{r-p}\binom{r-p}s\binom n{r-p-s}=\binom{n+r-p}{r-p}$，得到
$$
\begin{aligned}
A_r&=\sum_{p=0}^r\binom rp\binom n{r-p}\binom{n+r-p}r,\\
H_r&=\binom nr\sum_{p=0}^r\binom rp\binom{2n-r}{n-p}\binom{n+r-p}{r-p}.
\end{aligned}
$$

对于每一个 $0\le p\le r\le n$，嵌套选取公式及对称性给出
$$
\begin{aligned}
\binom{2n-r}{n-r}\binom n{r-p}
 &=\binom{2n-r}{n-p}\binom{n-p}{n-r},\\
\binom{n-p}{n-r}\binom{n+r-p}r
 &=\binom nr\binom{n+r-p}{r-p}.
\end{aligned}
$$
两行连用就逐项证明了所需等式。于是对每个 $j\le n$ 都有 $L_{n,j}=R_{n,j}$，乘回 $w_j$ 并求和即得原命题。整个推导包含 $n=0$。在 $j=0$ 时两行均为 $\binom{2n}n$，在 $j=n$ 时两行均为 $\sum_k\binom nk^2\binom{n+k}n^2$。

## 附录：早期 Sears 路线（未形式化）

置 $D=n-j+1$、$B=\binom{2n-j}n$。左行首项为 $B$，第 $k+1$ 项与第 $k$ 项之比为
$$
\frac{(j-k)(n-k)(n+k+1)^2}{(k+1)^3(D+k)}\quad (0\le k<j).
$$
右行中 $k<n-j$ 的项为零。令 $k=n-j+r$，首项为 $B\binom nj^2$，相邻项之比为
$$
\frac{(j-r)^2(n+r+1)(2n-j+r+1)}{(r+1)(D+r)^3}\quad (0\le r<j).
$$
这些首项与比值逐项确定了下面两个终止级数，包括只有一项的情况。
$$
\begin{aligned}
L_{n,j}/B
 &= {}_4F_3\!\left(\begin{matrix}-j,n+1,-n,n+1\\D,1,1\end{matrix};1\right),\\
R_{n,j}/\left(B\binom nj^2\right)
 &= {}_4F_3\!\left(\begin{matrix}-j,n+1,2n-j+1,-j\\D,D,D\end{matrix};1\right).
\end{aligned}
$$

将 Sears 变换的截断指标置为 $j$，取 $0<q<1$，并令
$(a,b,c,d,e,f)=(q^{n+1},q^{-n},q^{n+1},q^D,q,q)$。平衡条件 $def=abc\,q^{1-j}$ 两边都是 $q^{n-j+3}$。第一条等式变换后的上参数的指数为 $-j,n+1,2n-j+1,-j$，下参数的指数均为 $D$。前因子为 $q^{(n+1)j}(q^{-n};q)_j^2/(q;q)_j^2$，当 $q\to1^-$ 时趋于 $((-n)_j/j!)^2=\binom nj^2$。两侧至多有 $j+1$ 项，普通下参数均为正数，逐项取极限合法。这也直接证明 $L_{n,j}=R_{n,j}$。[NIST DLMF 17.9.14](https://dlmf.nist.gov/17.9.E14)

OEIS 记录了 Lien-Hung Su 于 2026 年 11 月 17 日给出的证明。其论文第 10 节定理 10.1（第 25–26 页）证明了同一个常数项公式，逐次取系数后使用经典 Whipple 变换。本文给出的有限二项式证明已在 Lean 中实现。所给 Sears 推导独立核对至上式，超几何变换本身只在纸笔论证中使用。[OEIS 条目原始记录](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A220/A220119.seq) · [Su 的论文](https://doi.org/10.5281/zenodo.23980342) · [NIST DLMF 16.4.14](https://dlmf.nist.gov/16.4.E14)
