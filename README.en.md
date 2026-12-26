# Why Only 2027?

**A formal proof of uniqueness for a quadruple-counting equation** · v0.5 · Lean 4.19.0

[中文](README.md) · [Proof in Chinese](docs/proof.pdf) · [Theorem](lean/NativeFullTheorem.lean) · [Audit](lean/Audit.lean)

> **Problem source**　Thanks to **漫士沉思录** for sharing [this problem](docs/problem.png) in a Bilibili post on December 25, 2026 at 17:35.
>
> Try the problem first if you like. The solution and Lean 4 proof below are part of this independent project. AI assisted with review and editing.

## The problem

For a positive integer $m$, let $f(m)$ count the quadruples of positive integers $a\le b\le c\le d$ with $ad=bc=m$. The equation

$$
f(n)^2+f(n+1)^2+f(n+2)^2=n
$$

has exactly one positive integer solution, **$n=2027$**. The three counts are 1, 45 and 1.

## Proof outline

Write $\tau(m)$ for the divisor count. The two smaller entries form a weakly increasing pair of divisors at most $\sqrt m$, so $f(m)=k(k+1)/2$ for $k=\lceil\tau(m)/2\rceil$. Among $n,n+1,n+2$, choose an integer $m$ maximizing the divisor count. Explicit divisor estimates imply $m<10^{23}$, and every prime factor of $m$ is below 60000. Lean checks the reduction, the coverage of the search and the exclusion of all remaining alternatives.

## Reproduce the proof

With Git, Bash and Lean 4.19.0 including Lake installed, run from the repository root

```bash
bash scripts/verify.sh
```

The first run needs network access to download mathlib and its dependencies. The script builds the project, imports the theorem in a new process, and checks the statement and its reported axioms.

```lean
theorem original_equation_unique (n : ℕ) :
  OriginalFinal2027.OriginalSol n ↔ n = 2027
```

[OriginalSol](lean/OriginalFinal2027.lean) requires positivity and uses the [original quadruple count](lean/OriginalCount.lean). The theorem depends on `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The use of `native_decide` means that the native compiler and runtime are part of the trusted computing base.

An optional independent C++17 check requires a compiler supporting `__int128`.

```bash
bash scripts/check-search.sh
```

This enumeration includes 2027 and compares its full output against [the recorded counts](checks/expected.txt). It is independent of the formal proof. The [research notes](docs/research/README.md) describe earlier approaches.
