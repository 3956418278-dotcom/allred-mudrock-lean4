# Allred–Mudrock Conjecture (`conj:join`): Complete Proof & Lean 4 Formalization

# Allred–Mudrock 计数色可选联图猜想的完整数学证明与 Lean 4 形式化验证

> **CI Verification:** [`.github/workflows/verify.yml`](.github/workflows/verify.yml) · **License:** [MIT](LICENSE)

---

## English Overview

This repository contains a **100% self-contained elementary mathematical proof**, **multi-database openness & mathematical audit**, **zero-dependency Python computational verification (2,109/2,109 exact checks)**, and a **kernel-verified Lean 4.36.0 + Mathlib v4.36.0 formalization** (2,569 lines, **0 `sorry`**, **0 `admit`**, **0 custom axioms**, standard axioms `[propext, Classical.choice, Quot.sound]` only) resolving the **Allred–Mudrock Conjecture (`conj:join`)** in full generality.

### Conjecture & Main Theorem

Proposed by Sarah Allred and Jeffrey A. Mudrock (*"Enumerative Chromatic Choosability"*, `arXiv:2505.05662` / *Electron. J. Combin.* **33** (2026), `DOI: 10.37236/14176`; explicitly listed as open in `arXiv:2605.10861`, `arXiv:2610.15132`, and `arXiv:2611.28340`, Nov 20, 2026):

> **Theorem (`allred_mudrock_join_explicit` / `allred_mudrock_join_conjecture` / `allred_mudrock_join_eq_inf`):**
> For every finite simple graph $G = (V, E)$ with $n = |V|$ vertices and $e = |E|$ edges, let
> $$M_0 := 2^{e+1}, \qquad D(n, m) := n^2 + 2mn + m, \qquad P_{\mathrm{AM}}(n, e) := \begin{cases} 1, & n = 0, \\ D(n, M_0)\bigl(1 + 2^{n+1} M_0(M_0 + 1)\bigr), & n \ge 1. \end{cases}$$
> Then for every $p \ge P_{\mathrm{AM}}(n, e)$, every $M \in \mathbb{N}$, every color universe $\alpha$ with decidable equality, and every $M$-assignment $L : V(K_p \vee G) \to \mathrm{Finset}\,\alpha$,
> $$P(K_p \vee G, L) \ge P(K_p \vee G, M).$$
> In particular, $K_p \vee G$ is **enumeratively chromatic-choosable**: $P_\ell(K_p \vee G, M) = P(K_p \vee G, M)$ for all $M \in \mathbb{N}$.

### Proof Architecture (Four Elementary Modules, Pure `Nat` Combinatorics)

| Lean 4 File | Lines | Mathematical Module | Key Theorems |
|---|---:|---|---|
| [`lean/OpenMathProof/AllredMudrock/Defs.lean`](lean/OpenMathProof/AllredMudrock/Defs.lean) | 523 | Core definitions, Mathlib `SimpleGraph.Coloring` bridge, Lemma 0, Module A | `chromPolyCount_eq_card_coloring`, `join_preserve` |
| [`lean/OpenMathProof/AllredMudrock/Switching.lean`](lean/OpenMathProof/AllredMudrock/Switching.lean) | 362 | Module C: One-step bipartite switching lemma on $K_p$ & pure-`Nat` sum bound | `kp_switching_step`, `kp_switching_bound` |
| [`lean/OpenMathProof/AllredMudrock/Donner.lean`](lean/OpenMathProof/AllredMudrock/Donner.lean) | 924 | Module B: Self-contained inclusion-exclusion Donner threshold ($m \ge 2^{e+1}$) | `donner_threshold` |
| [`lean/OpenMathProof/AllredMudrock/JoinECC.lean`](lean/OpenMathProof/AllredMudrock/JoinECC.lean) | 757 | Module D: Fixed-$m$ join theorem + full assembly | `fixed_m_join_ecc`, `allred_mudrock_join_explicit`, `allred_mudrock_join_conjecture`, `allred_mudrock_join_eq_inf` |
| [`lean/OpenMathProof.lean`](lean/OpenMathProof.lean) | 3 | Root module export | Exports `OpenMathProof.AllredMudrock.JoinECC` |
| **Total** | **2,569** | **Zero `sorry` / `admit` / custom axioms** | **All 8 main theorems use only `[propext, Classical.choice, Quot.sound]`** |

---

## 中文简介

本仓库包含公开未解决图论猜想——**Allred–Mudrock 完全联图计数色可选性猜想（`conj:join`）**——的**100% 自包含初等数学证明**、**跨数据库未解决状态与逐行数学审计报告**、**零第三方依赖的 Python 精确计算校验脚本（2,109/2,109 项通过）**，以及基于 **Lean 4.36.0 + Mathlib v4.36.0** 的**完整机器内核形式化验证**（共 2,569 行，**零 `sorry` / `admit` / 自定义 `axiom` / `native_decide`**，全部 8 个旗舰定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`）。

### 核心文档索引

- **完整中文总报告（证明 + 未解决查重 + 计算验证 + Lean 4 核验）**：[`PROOF_AND_LEAN_VERIFICATION.md`](PROOF_AND_LEAN_VERIFICATION.md)
- **完整英文数学证明**：[`docs/PROOF_EN.md`](docs/PROOF_EN.md)
- **未解决状态查重与逐行数学审计报告**：[`docs/AUDIT_OPENNESS_AND_MATH.md`](docs/AUDIT_OPENNESS_AND_MATH.md)
- **Lean 4 声明忠实性与反作弊内核审计报告**：[`docs/AUDIT_LEAN4.md`](docs/AUDIT_LEAN4.md)
- **Lean 4 形式化源码与公理核验脚本**：[`lean/OpenMathProof/AllredMudrock/`](lean/OpenMathProof/AllredMudrock/) 与 [`lean/verify_axioms.lean`](lean/verify_axioms.lean)
- **纯 Python 3 标准库精确计算验证脚本**：[`scripts/verify_allred_mudrock.py`](scripts/verify_allred_mudrock.py)

---

## Quickstart / 快速复现（零本地依赖）

### 1. Lean 4 Formal Proof Verification / Lean 4 形式化验证

Prerequisites: [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0` from `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get
lake build
lake env lean verify_axioms.lean
```

Optional anti-cheat keyword scan (expected: zero matches):

```bash
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|opaque|trustCompiler|skipKernelTC|sorryAx)\b' lean/OpenMathProof/
```

### 2. Computational Stress-Test / Python 精确计算验证

Uses **only Python 3 standard library** (`itertools`, `random`, `collections` — zero `pip` installs required):

```bash
python3 scripts/verify_allred_mudrock.py
```

Expected output: `2,109` exact checks across the Switching Lemma (1,575), Donner Inclusion-Exclusion Lemmas (450), and Good Coloring Lower Bound (84), ending with `ALL LEMMAS VERIFIED 100% WITH ZERO FAILURES!`.

---

## License

Released under the [MIT License](LICENSE).
