# OEIS A220119：两个命题的纸笔证明与 Lean 验证

简体中文 · [English](README.en.md)

这个仓库整理了 Frédéric Chapoton 在 [OEIS A220119](https://oeis.org/A220119) 提出的两个命题。两条命题都已有公开证明。这里记录的是可以逐步阅读、用 Lean 复核的解法，不主张首证或优先权。

| 命题 | 纸笔证明 | Lean 源码与复现 |
| --- | --- | --- |
| **第一条：整除性。** 对 $n>0$，$(n+1)(n+2)$ 整除 A220119 的第 $n$ 项。 | [完整证明](first-conjecture/PROOF.zh.md) | [源码](first-conjecture/A220119.lean) · [复现说明](first-conjecture/README.md) |
| **第二条：常数项。** 对 $n\ge0$，同一个双重二项式和等于指定五变量 Laurent 多项式的 $n$ 次幂的常数项。 | [完整证明](second-conjecture/PROOF.zh.md) | [源码](second-conjecture/A220119Second.lean) · [复现说明](second-conjecture/README.md) |

## 这两条路线有什么不同？

**第一条。** 本仓库与 [Wentao Li 的 Lean 证明](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/v1.0.0/LeanOeisProofs/A220119.lean) 都逐项处理 $n+1$。差别主要在 $n+2$：Li 的证明使用 Vandermonde 卷积后的二项式权重、辅助和及小素数的 Lucas 同余；本仓库将双重和写成平移多项式平方的一个系数，从相邻系数递推推出模 $n+2$ 的微分同余，再用偶性补上最后一步，避免在模偶数的环里直接约掉 $2$。

**第二条。** 本仓库与 [Lien-Hung Su 的证明](https://doi.org/10.5281/zenodo.23980342)（定理 10.1，第 25–26 页）都从逐次取系数出发。Su 把所得的有限和归约为 Whipple 的终止平衡超几何变换；本仓库的 Lean 路线把两边展开到同一组二项式系数，只用有限的 Vandermonde 卷积和嵌套选取公式逐项对齐。纸笔证明末尾另保留一条用 Sears 变换的早期路线，该路线没有形式化。[OEIS 原始条目](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A220/A220119.seq)列有两项前人工作的出处。

希望这些推导能给后来遇到类似整除问题或常数项恒等式的人一点灵感，也让想学 Lean 的读者能对着纸笔推导逐步复核。
