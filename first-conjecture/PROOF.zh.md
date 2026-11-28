# OEIS A220119 的整除性：一个初等证明

**命题。** 对任意整数 $n\ge1$，记
$$
b_j=\binom nj^{\!2}\binom{n+j}{n},\qquad
A_n=\sum_{j,k=0}^{n}b_jb_k\binom{j+k}{n}.
$$
则 $(n+1)(n+2)\mid A_n$。这里约定上标小于下标时，二项式系数为零。这是 [OEIS A220119](https://oeis.org/A220119) 中的第一个猜想；下文不主张首证或优先权。

## 一、每一项都能被 $n+1$ 整除

恒等式
$$
(t-n)\binom tn=(n+1)\binom t{n+1}
$$
对一切 $t\ge0$ 成立。令 $T=b_jb_k\binom{j+k}n$。分别取 $t=n+j,n+k,j+k$，在模 $n+1$ 下得到
$$
 jT\equiv kT\equiv (j+k+1)T\equiv 0.
$$
用最后一个式子减去前两个，得到 $T\equiv0$。求和可知 $n+1\mid A_n$。

## 二、把第二个因子变成多项式问题

设 $m=n+2$，并定义整系数多项式
$$
F(z)=\sum_{j=0}^n b_jz^j,\qquad G(x)=F(1+x).
$$
由二项式定理，$(1+x)^{j+k}$ 的 $x^n$ 项系数恰好是 $\binom{j+k}n$，所以
$$
 A_n=[x^n]G(x)^2.
$$

在 $j>n$ 时取 $b_j=0$。有两个普通的二项式恒等式：
$$
 j(j-1)\binom{n+j}n=(n+1)(n+2)\binom{n+j}{n+2},
\quad
 (j+1)^3b_{j+1}=(n-j)^2(n+j+1)b_j.
$$
第二式可由相邻二项式系数的比值清除分母得到；$j\ge n$ 时两端同时为零。第一式表明 $j(j-1)b_j\equiv0\pmod m$，所以 $F''\equiv0\pmod m$。下文的多项式同余均指每个系数分别同余。

现在把第二式模 $m$ 化简。左端的 $(j+1)^3$ 可以换成 $(j+1)$，因为差是 $j(j+1)(j+2)$，乘以 $b_{j+1}$ 后为零。右端用 $n\equiv-2$ 得到 $(j+2)^2(j-1)b_j$，其中 $(j+2)^2(j-1)-4(j-1)=j(j-1)(j+4)$，乘以 $b_j$ 后也为零。故
$$
 (j+1)b_{j+1}\equiv4(j-1)b_j\pmod m.
$$
这正是多项式同余 $F'\equiv4zF'-4F$ 的逐项表述。代入 $z=1+x$，两条微分关系变成
$$
 G''\equiv0,\qquad 4G\equiv(3+4x)G'\pmod m.
$$

## 三、提取 $x^n$ 的系数

令
$$
 L=G',\quad K=G-xL,\quad U=K^2,\quad V=KL,\quad W=L^2.
$$
由上一步，$L'=G''\equiv0$、$K'=-xG''\equiv0$，且 $4K\equiv3L$，故 $4V\equiv3W\pmod m$。

写 $P_r=[x^r]P$，对负下标约定 $P_r=0$。因为 $V',W'\equiv0$，逐项取系数给出 $rV_r\equiv rW_r\equiv0$。分两处使用：

- 当 $r=n-1=m-3$ 时，有 $3V_r\equiv3W_r\equiv0$。再由 $4V_r\equiv3W_r$ 得 $4V_r\equiv0$，相减即 $V_r\equiv0$。
- 当 $r=n-2=m-4$ 时，有 $4V_r\equiv4W_r\equiv0$。同理 $3W_r\equiv4V_r\equiv0$，相减即 $W_r\equiv0$。

而 $G^2=U+2xV+x^2W$，所以 $A_n\equiv U_n\pmod m$。

**关键是最后一个因子 $2$。** 我们没有假定 $2$ 在模 $m$ 意义下可逆。精确恒等式 $U'=2KK'$ 给出 $U'$ 的每个系数都被 $2m$ 整除，特别是 $2m\mid nU_n$。另一方面，
$$
 \binom nj\binom{n+j}{n}
 =\binom{n+j}{2j}\binom{2j}{j}.
$$
对 $1\le j\le n$，$\binom{2j}{j}=2\binom{2j-1}{j-1}$ 是偶数。又 $b_0=1$，故 $F\equiv G\equiv K\equiv U\equiv1\pmod2$，从 $n>0$ 得 $2\mid U_n$。因此 $mU_n$ 和 $nU_n$ 都被 $2m$ 整除，相减便有
$$
2m\mid(m-n)U_n=2U_n.
$$
在整数里约去 $2$，得到 $m\mid U_n$，即 $n+2\mid A_n$。

最后，连续整数 $n+1,n+2$ 互素，两者的乘积因而整除 $A_n$。证毕。$n=0$ 时 $A_0=1$，所以不能删去 $n>0$。
