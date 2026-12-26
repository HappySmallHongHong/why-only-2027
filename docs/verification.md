# 复验与证明边界

[返回首页](../README.md) · [完整推导](proof.md) · [最终定理](../lean/NativeFullTheorem.lean)

[本地导入与公理核对输出](lean-output.txt)来自 v0.4 在 Apple 芯片 Mac 上的 Lake 构建。v0.5 的 20 个 Lean 文件、工具链、依赖锁文件和复验脚本与该版本逐字节一致，故保留原记录的版本号。GitHub Actions 的运行记录以仓库 Actions 页面为准。

## 复现环境

- [lean-toolchain](../lean-toolchain) 固定 Lean 4.19.0。Lake 随工具链提供。
- [lakefile.toml](../lakefile.toml) 指定 mathlib4 的 [v4.19.0 提交](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b)。[lake-manifest.json](../lake-manifest.json) 锁定间接依赖。
- 推荐在新解压或新克隆的目录中执行。准备 Git、Bash、curl 和系统链接工具，首次运行需要网络。macOS 可安装 Xcode 命令行工具。

在仓库根目录运行

```bash
bash scripts/verify.sh
```

脚本先检查 Lean 版本，并为首次构建获取浅克隆的 mathlib。它按模块名下载所需的依赖缓存，随后由 Lake 构建 20 个工程模块。项目源码不使用预先分发的项目对象。原生模块加载时会执行搜索，初次构建可能有几分钟没有新输出。已有构建结果时 Lake 会增量编译。若要重新执行全部项目计算，请在新目录中解压同一份源码再运行。

在 macOS 上，脚本未检测到部署目标时使用 `MACOSX_DEPLOYMENT_TARGET=14.0`。如果调用终端已设置其他目标值且动态库无法加载，可在新解压的目录中执行 `MACOSX_DEPLOYMENT_TARGET=14.0 bash scripts/verify.sh`。

## 检查命题和公理

构建完成后，可分别运行以下命令。

```bash
lake env lean lean/CheckImported.lean
lake env lean lean/Audit.lean
```

第一个命令独立导入已编译的定理，预期有以下两行输出。

```text
original_equation_unique (n : ℕ) : OriginalFinal2027.OriginalSol n ↔ n = 2027
'original_equation_unique' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

第二个命令显示四元组集合的定义、正性与次序条件，并核对用集合基数重述的命题。`audit_quadruples` 复用主定理，便于检查题面对应关系。两份输出分别保存在本地的 `.lake/theorem.txt` 和 `.lake/audit.txt`。

- `propext`、`Classical.choice` 和 `Quot.sound` 分别涉及命题外延、经典选择及商类型。
- `Lean.ofReduceBool` 来自 `native_decide`，涉及有限搜索、素数表和若干算术基例。结论依赖 Lean 编译器、原生工具链及运行时正确工作。
- 检查脚本要求主定理与重述定理的公理输出和上面的列表完全一致。引入 `sorryAx` 或新的定理公理会使比对失败。

## 从题面追踪到计算

1. [OriginalCount.lean](../lean/OriginalCount.lean) 的 `quadruples_iff` 核对正整数条件，`originalF_eq` 建立约数公式。[OriginalFinal2027.lean](../lean/OriginalFinal2027.lean) 将题面命题归约为约数函数方程。
2. [Verify2027.lean](../lean/Verify2027.lean) 的 `sol_2027` 单独验证存在性。于是 [Search2027Core.lean](../lean/Search2027Core.lean) 中的 `testPair` 可以跳过 2027，专门排除其他解。
3. [FactorizationBridge.lean](../lean/FactorizationBridge.lean) 将真实质因数分解送入搜索。[Coverage2027.lean](../lean/Coverage2027.lean) 的 `scan_complete` 保证覆盖。[TestSound.lean](../lean/TestSound.lean) 证明相邻整数筛选不会排除真解。
4. [Final2027.lean](../lean/Final2027.lean) 在有限布尔结果为真的前提下证明唯一性。[FastNativeCheck.lean](../lean/FastNativeCheck.lean) 实际计算加速版结果。[NativeFullTheorem.lean](../lean/NativeFullTheorem.lean) 内的 `FastBridge.result_eq` 将其转回核心搜索，得到没有额外搜索前提的定理。
5. [FastBridge.lean](../lean/FastBridge.lean) 是原工程另行保留的等价性证明副本，单独编译。最终模块已内含该证明，使用者只需导入 `NativeFullTheorem`，请勿同时导入两个含同名声明的模块。

## 数值交叉检查

```bash
bash scripts/check-search.sh
```

[独立程序](../checks/check.cpp) 使用 C++17 的有符号 128 位整数和溢出陷阱。它检查包括 2027 在内的候选，逐行比对[预期输出](../checks/expected.txt)。

| 阶段 | 数量 |
|---|---:|
| 小于 60000 的质数 | 6,057 |
| 通过最大项双边界的整数 | 35,183,982 |
| 符合下界的位置 | 105,551,940 |
| 通过第一层筛选的位置 | 6,187 |
| 仍有可行配对的位置 | 1 |

唯一保留的位置给出 $m=2028$、$t=18$、$i=1$，所以 $n=2027$。独立程序校验搜索结果。全范围覆盖以及唯一性由 Lean 工程证明。
