# 为什么只有 2027？

**四元组计数方程的唯一解与形式化证明** · v0.5 · Lean 4.19.0

[English](README.en.md) · [中文证明](docs/proof.md) · [PDF](docs/proof.pdf) · [Lean 主定理](lean/NativeFullTheorem.lean) · [复验说明](docs/verification.md)

> **题目来源**　B 站 UP 主 **漫士沉思录** 于 2026 年 12 月 25 日 17:35 在动态中分享了[这道题](docs/problem.png)。感谢分享！
>
> 想自己试一试，可以先看题面。下面给出本项目的解答与 Lean 4 证明。项目使用了 AI 辅助复核和整理。

## 题目

对正整数 $m$，记 $f(m)$ 为满足 $1\le a\le b\le c\le d$ 且 $ad=bc=m$ 的正整数四元组 $(a,b,c,d)$ 的个数。要找出满足下式的所有正整数 $n$。

$$
f(n)^2+f(n+1)^2+f(n+2)^2=n
$$

**唯一解为 $n=2027$。** 其中 2027 和 2029 都是质数，$2028=2^2\cdot3\cdot13^2$ 有 18 个正约数。三个计数分别为 1、45、1，代入得到 $1^2+45^2+1^2=2027$。

## 为什么只有这一个解

固定 $m$ 后，选定 $a,b$ 就确定了 $c=m/b$ 和 $d=m/a$。因此只需从不超过 $\sqrt m$ 的正约数里允许重复地选两个，按非降顺序排列。记 $\tau(m)$ 为正约数个数，则

$$
k=\left\lceil\frac{\tau(m)}2\right\rceil,\qquad f(m)=\frac{k(k+1)}2.
$$

设 $H(t)$ 是将上式中的 $\tau(m)$ 换为 $t$ 后所得计数的平方。从 $n,n+1,n+2$ 中选一个约数个数最多的数 $m$，令 $t=\tau(m)$，则 $H(t)+2\le m\le3H(t)+2$。结合约数函数的乘积估计，可以证明 $m<10^{23}$ 且每个质因子都小于 60000。由此得到可穷尽的候选集合。

| 证明步骤 | 对应源码 |
|---|---|
| 四元组与约数对的双射 | [OriginalCount](lean/OriginalCount.lean) |
| 最大项与存在性 | [Verify2027](lean/Verify2027.lean) |
| 有限上界与质因子限制 | [FactorBounds](lean/FactorBounds.lean) · [FactorPrimeBound](lean/FactorPrimeBound.lean) · [ArithmeticBounds](lean/ArithmeticBounds.lean) |
| 搜索覆盖与邻项排除 | [Coverage2027](lean/Coverage2027.lean) · [NeighborBounds](lean/NeighborBounds.lean) · [TestSound](lean/TestSound.lean) |
| 原生计算与最终定理 | [FastNativeCheck](lean/FastNativeCheck.lean) · [NativeFullTheorem](lean/NativeFullTheorem.lean) |

## 在本地验证

准备 Git、Bash、[Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) 和 Lake。使用 elan 时，仓库中的 `lean-toolchain` 指定了版本。在仓库根目录运行

```bash
bash scripts/verify.sh
```

首次运行会联网获取锁定版本的 mathlib 和依赖缓存，然后构建全部模块，在新进程中导入定理，并检查公理列表。成功时最后一行是 `PASS · Proof2027`。

```lean
theorem original_equation_unique (n : ℕ) :
  OriginalFinal2027.OriginalSol n ↔ n = 2027
```

[OriginalSol](lean/OriginalFinal2027.lean) 包含正性条件和原始四元组计数。[Audit](lean/Audit.lean) 用四元组集合的基数重述定理，便于对照题面。证明使用 `native_decide`，依赖 Lean 的原生编译与运行时。完整的[公理列表和验证范围](docs/verification.md)可供复核。

## 独立数值复核

装有支持 `__int128` 的 C++17 编译器时，可单独运行

```bash
bash scripts/check-search.sh
```

程序保留 2027 参与搜索。35,183,982 个候选整数对应 105,551,940 个待检位置，最终只剩 $(m,t,i)=(2028,18,1)$，即 $n=m-i=2027$。程序会逐行比对[基准输出](checks/expected.txt)。Lean 证明不需要这份 C++ 输出。

[阶段研究](docs/research/README.md) · [版本记录](CHANGELOG.md) · [自动验证配置](.github/workflows/verify.yml)
