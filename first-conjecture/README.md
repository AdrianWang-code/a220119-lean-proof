# 第一条猜想：整除性

对任意正整数 $n$，OEIS A220119 的第 $n$ 项被 $(n+1)(n+2)$ 整除。$n=0$ 时该项为 $1$，不在此结论的范围内。

- [完整纸笔证明](PROOF.zh.md)
- [Lean 源码](A220119.lean)，主定理为 `A220119.conjecture`
- [此前的 Lean 验证记录](verification.txt)；日志中的 `Mathlib/A220119.lean` 是当时的构建路径，源码与此处相同，可按记录中的 SHA-256 核对。
- [原始发布压缩包](A220119-Lean4.zip)，仅为保留原件；读者可直接使用本目录的展开文件。

## Lean 验证

安装 elan 后，在本目录运行：

```sh
lake update
lake exe cache get Mathlib/Algebra/Polynomial/Derivative.lean Mathlib/Data/Nat/Choose/Central.lean Mathlib/Data/Nat/GCD/Basic.lean Mathlib/Tactic.lean
lake build
lake env lean A220119.lean
```

项目指定 Lean 4.26.0 与 Mathlib v4.26.0。主定理的原验证记录只列出 `propext`、`Classical.choice`、`Quot.sound`。另可运行 `python3 check.py` 做有限数值检查；它不参与一般证明。
