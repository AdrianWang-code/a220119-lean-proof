# 第二条猜想：五变量常数项公式

对所有自然数（包括零），A220119 的双重二项式和等于指定的五变量 Laurent 多项式的幂的常数项。[完整纸笔证明（含早期 Sears 路线附录）](PROOF.zh.md)。

## Lean 验证

[A220119Second.lean](A220119Second.lean) 里的 `row_identity` 证明逐行恒等式，`extract_five` 从六个因子的五变量分子出发取系数，`denominator_mul_inverse` 核验负指数单项式乘以 $abcde$ 等于 $1$。`chapoton` 对任意 `n : ℕ` 把原 Laurent 多项式的五变量常数项等同于 OEIS 定义的自然数双和。命名空间是 `A220119Second`。

项目固定为 Lean 4.26.0、Mathlib v4.26.0，Mathlib 提交为 `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`。在项目根目录执行

```sh
lake build
lake env lean A220119Second.lean
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) 从编译好的模块导入主定理，将分子的六个因子、五个指数零和 OEIS 双和全部展开，独立核对最终命题的表述。

如果是首次安装 Mathlib，可以在构建前用 `lake exe cache get` 获取该版本的预编译缓存。项目附带的 `lake-manifest.json` 锁定了依赖。`verification.txt` 保存了云端实际执行的输出。对主定理执行 `#print axioms A220119Second.chapoton` 的结果是

```text
'A220119Second.chapoton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

可选的 `python3 check.py` 用独立的五变量稀疏多项式乘法核验 $0\le n\le8$，用整数核验 $n\le80$ 各行，用有理数核验 $n\le20$ 的两个级数归一化。覆盖所有自然数的结论来自上述 Lean 定理。
