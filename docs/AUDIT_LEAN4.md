# Independent Lean 4 Statement-Fidelity & Anti-Cheat Audit: Allred–Mudrock Conjecture (`conj:join`)

- **Audit Scope:** Independent Lean 4 Statement-Fidelity, Anti-Cheat, and Kernel Verification
- **Audit Date:** November 27, 2026
- **Project Root:** `lean/`
- **Toolchain Verified:** `leanprover/lean4:v4.36.0`, `mathlib` `v4.36.0` (standard `lakefile.toml`, zero custom compiler/kernel flags)
- **OVERALL VERDICT:** **`LEAN AUDIT: PASS`**

---

## 1. Audited Files & Exact Line Counts

| File | Lines | Contents Audited |
|---|---:|---|
| `OpenMathProof.lean` | 3 | Root export (`Basic`, `SmokeTest`, `AllredMudrock.JoinECC`) |
| `OpenMathProof/AllredMudrock/Defs.lean` | 523 | Core definitions, Mathlib `SimpleGraph.Coloring` bridge, Lemma 0, Module A (`join_preserve`) |
| `OpenMathProof/AllredMudrock/Switching.lean` | 362 | Module C (`kp_switching_step`, `kp_switching_bound`) |
| `OpenMathProof/AllredMudrock/Donner.lean` | 924 | Module B (`donner_threshold`) |
| `OpenMathProof/AllredMudrock/JoinECC.lean` | 757 | Module D (`fixed_m_join_ecc`) + assembly (`allred_mudrock_join_explicit`, `allred_mudrock_join_conjecture`, `allred_mudrock_join_eq_inf`) |
| **Total** | **2,569** | **100% independently verified** |

---

## 2. Statement-Fidelity Audit (**PASS**)

We inspected every definition and theorem signature directly in the source files and via `#check` in `lake env lean verify_axioms.lean`:

1. **`IsProperListColoring` (`Defs.lean:29-30`):**
   `(∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v)` — exact textbook definition of a proper $L$-coloring.
2. **`listColorings` & `listColorCount` (`Defs.lean:33-40`, `mem_listColorings:76-79`):**
   `((Fintype.piFinset L).filter (fun f => ∀ u v, G.Adj u v → f u ≠ f v)).card`, with `f ∈ listColorings G L ↔ IsProperListColoring G L f`. Works over **any** universe-polymorphic color type `{α : Type u_2} [DecidableEq α]` (no artificial `[Fintype α]` restriction!).
3. **`chromPolyCount` & Mathlib Bridge (`Defs.lean:44-46, 84-108`):**
   `chromPolyCount G M := listColorCount G (fun _ => Finset.range M)`, and `chromPolyCount_eq_card_coloring` proves by explicit bijection `chromPolyCount G M = Fintype.card (G.Coloring (Fin M))` using Mathlib's canonical `SimpleGraph.Coloring`.
4. **`joinComplete` (`Defs.lean:49-65`):**
   Simple graph on `Fin p ⊕ V` where:
   - `.inl i` is adjacent to `.inl j` iff `i ≠ j` (exact complete graph $K_p$),
   - `.inl _` and `.inr _` are always adjacent (complete bipartite join edges),
   - `.inr a` is adjacent to `.inr b` iff `G.Adj a b` (exact copy of $G$),
   - Symmetry and irreflexivity (`symm`, `loopless`) proved directly. 100% faithful to $K_p \vee G$.
5. **Flagship Theorems (`JoinECC.lean:652-746`):**
   - `allred_mudrock_join_explicit`: holds for all `{V : Type u_1} [Fintype V] [DecidableEq V]`, all `G : SimpleGraph V`, all `p ≥ allredMudrockThreshold (Fintype.card V) G.edgeFinset.card`, all `M : ℕ`, all `{α : Type u_2} [DecidableEq α]`, and all `M`-assignments `L`.
   - `allred_mudrock_join_conjecture`: proves `∃ p > 0` such that `P(K_p ∨ G, M) ≤ P(K_p ∨ G, L)` for every `M : ℕ` and every `M`-assignment `L` over any `{α : Type u_2} [DecidableEq α]`.
   - `allred_mudrock_join_eq_inf`: additionally proves exact attainment of the infimum `sInf {k | ∃ L : Fin p ⊕ V → Finset ℕ, (∀ w, (L w).card = M) ∧ listColorCount (joinComplete p G) L = k} = chromPolyCount (joinComplete p G) M` for every `M : ℕ`, i.e., $P_\ell(K_p \vee G, M) = P(K_p \vee G, M)$ for all $M \in \mathbb{N}$ (exact published definition of enumerative chromatic choosability in Allred & Mudrock `arXiv:2505.05662` / *EJC* 2026).
   - **Zero** vacuous hypotheses, **zero** `Nat` subtraction traps, **zero** universe loopholes, **zero** weakened quantifiers.

---

## 3. Anti-Cheat & Toolchain Audit (**PASS**)

- **`lakefile.toml`:** Standard Mathlib v4.36.0 project with `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `maxSynthPendingDepth = 3`. Zero unsafe or kernel-bypassing flags.
- **Keyword Scan across ALL `.lean` files under `OpenMathProof/`:**
  - `grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|opaque|meta|trustCompiler|skipKernelTC|sorryAx)\b' OpenMathProof/` → **0 matches**.
  - Substring scan `(sorry|admit|native_decide|implemented_by|trustCompiler|skipKernelTC|sorryAx)` on `OpenMathProof/AllredMudrock/` → **0 matches**.

---

## 4. Independent Kernel Verification Transcript (`lake build` + `lake env lean verify_axioms.lean`)

### 4.1 Build Check
- `lake build` exited with **code 0**: `Build completed successfully (2330 jobs).`
- Zero proof/linter/sorry/unused-variable warnings (only benign Lean 4.36 module-system import suggestions on `Mathlib.Tactic.*` imports).

### 4.2 Exact Kernel `#check` Output
```lean
@chromPolyCount_eq_card_coloring : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj] (M : ℕ) [inst_3 : Fintype (G.Coloring (Fin M))],
  chromPolyCount G M = Fintype.card (G.Coloring (Fin M))

@join_preserve : ∀ {V : Type u_1} {α : Type u_2} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : DecidableEq α]
  (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj] (p m : ℕ),
  (∀ (L' : V → Finset α), (∀ (v : V), (L' v).card = m) → chromPolyCount G m ≤ listColorCount G L') →
    ∀ (L : Fin p ⊕ V → Finset α),
      (∀ (w : Fin p ⊕ V), (L w).card = p + m) →
        chromPolyCount (joinComplete p G) (p + m) ≤ listColorCount (joinComplete p G) L

@donner_threshold : ∀ {V : Type u_1} {α : Type u_2} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : DecidableEq α]
  (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj] {m : ℕ},
  2 ^ (G.edgeFinset.card + 1) ≤ m →
    ∀ (L : V → Finset α), (∀ (v : V), (L v).card = m) → chromPolyCount G m ≤ listColorCount G L

@kp_switching_bound : ∀ {p m d D : ℕ} {α : Type u_1} [inst : DecidableEq α] (L : Fin p → Finset α) (W : Finset α),
  (∀ (u : Fin p), (L u).card = p + m) →
    W.card = p + m - d →
      1 ≤ d →
        d ≤ D →
          D + 2 * D * m ≤ p →
            (p - D) * {φ ∈ listColorings ⊤ L | (Finset.image φ Finset.univ \ W).card < d}.card ≤
              2 * D * m * listColorCount ⊤ L

@fixed_m_join_ecc : ∀ {V : Type u_1} {α : Type u_2} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : DecidableEq α]
  (G : SimpleGraph V) [inst_3 : DecidableRel G.Adj] {m p : ℕ},
  1 ≤ Fintype.card V →
    1 ≤ m →
      fixedMThreshold (Fintype.card V) m ≤ p →
        ∀ (L : Fin p ⊕ V → Finset α),
          (∀ (w : Fin p ⊕ V), (L w).card = p + m) →
            chromPolyCount (joinComplete p G) (p + m) ≤ listColorCount (joinComplete p G) L

@allred_mudrock_join_explicit : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj] {p : ℕ},
  allredMudrockThreshold (Fintype.card V) G.edgeFinset.card ≤ p →
    ∀ (M : ℕ) {α : Type u_2} [inst_3 : DecidableEq α] (L : Fin p ⊕ V → Finset α),
      (∀ (w : Fin p ⊕ V), (L w).card = M) → chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L

@allred_mudrock_join_conjecture : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj],
  ∃ p,
    0 < p ∧
      ∀ (M : ℕ) {α : Type u_2} [inst_3 : DecidableEq α] (L : Fin p ⊕ V → Finset α),
        (∀ (w : Fin p ⊕ V), (L w).card = M) → chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L

@allred_mudrock_join_eq_inf : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj],
  ∃ p,
    0 < p ∧
      ∀ (M : ℕ),
        (∀ {α : Type u_2} [inst_3 : DecidableEq α] (L : Fin p ⊕ V → Finset α),
            (∀ (w : Fin p ⊕ V), (L w).card = M) →
              chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L) ∧
          sInf {k | ∃ L, (∀ (w : Fin p ⊕ V), (L w).card = M) ∧ listColorCount (joinComplete p G) L = k} =
            chromPolyCount (joinComplete p G) M
```

### 4.3 Exact Kernel `#print axioms` Output
```text
'OpenMathProof.AllredMudrock.chromPolyCount_eq_card_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.join_preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.donner_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.kp_switching_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.fixed_m_join_ecc' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.allred_mudrock_join_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.allred_mudrock_join_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'OpenMathProof.AllredMudrock.allred_mudrock_join_eq_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Final Verdict:** **`LEAN AUDIT: PASS`** — 100% faithful, zero cheats, kernel-verified under standard Lean axioms only.
