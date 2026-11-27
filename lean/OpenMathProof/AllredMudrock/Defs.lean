import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option linter.style.header false

/-!
# Core Definitions, Basic Coloring Identities, and Join Preservation

This module sets up the definitions for the Allred–Mudrock Conjecture (`conj:join`) on
enumerative chromatic choosability of complete graph joins `K_p ∨ G`, proves the basic
coloring identities (Lemma 0) and bridge to Mathlib's `SimpleGraph.Coloring`, and proves
Module A (`join_preserve`).
-/

namespace OpenMathProof.AllredMudrock

open scoped BigOperators

/-! ### Core Definitions -/

/-- A function `f : V → α` is a proper `L`-coloring of `G` if every vertex `v` receives a color
from its list `L v` and adjacent vertices receive distinct colors. -/
def IsProperListColoring {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) (f : V → α) : Prop :=
  (∀ v, f v ∈ L v) ∧ (∀ u v, G.Adj u v → f u ≠ f v)

/-- The finite set of all proper `L`-colorings of a finite simple graph `G`. -/
def listColorings {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) : Finset (V → α) :=
  (Fintype.piFinset L).filter (fun f => ∀ u v, G.Adj u v → f u ≠ f v)

/-- The number `P(G, L)` of proper `L`-colorings of `G`. -/
def listColorCount {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) : ℕ :=
  (listColorings G L).card

/-- The chromatic polynomial evaluation `P(G, M)`: the number of proper `M`-colorings of `G`
using the canonical color set `Finset.range M = {0, 1, ..., M - 1}`. -/
def chromPolyCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) : ℕ :=
  listColorCount G (fun _ => Finset.range M)

/-- The join `K_p ∨ G` of the complete graph `K_p` on `Fin p` and a simple graph `G` on `V`. -/
def joinComplete {V : Type*} (p : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin p ⊕ V) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr a, .inr b => G.Adj a b
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h.symm
    · trivial
    · trivial
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl i => exact h rfl
    | inr a => exact G.loopless.irrefl a h⟩

instance joinCompleteDecidableRel {V : Type*} (p : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (joinComplete p G).Adj := fun u v => by
  cases u <;> cases v
  · exact inferInstanceAs (Decidable (_ ≠ _))
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (G.Adj _ _))

@[simp]
theorem mem_listColorings {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} {f : V → α} :
    f ∈ listColorings G L ↔ IsProperListColoring G L f := by
  simp [listColorings, IsProperListColoring, Fintype.mem_piFinset]

/-! ### Bridge to Mathlib's `SimpleGraph.Coloring` -/

/-- `chromPolyCount G M` agrees with the cardinality of Mathlib's `G.Coloring (Fin M)`. -/
theorem chromPolyCount_eq_card_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) [Fintype (G.Coloring (Fin M))] :
    chromPolyCount G M = Fintype.card (G.Coloring (Fin M)) := by
  unfold chromPolyCount listColorCount
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun (f : V → ℕ) (hf : f ∈ listColorings G (fun _ => Finset.range M)) =>
      SimpleGraph.Coloring.mk
        (fun v => ⟨f v, Finset.mem_range.mp ((mem_listColorings.mp hf).1 v)⟩)
        (fun {u v} hadj h =>
          (mem_listColorings.mp hf).2 u v hadj (congrArg Fin.val h)))
    ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro f₁ hf₁ f₂ hf₂ heq
    funext v
    have hv := congrArg (fun (c : G.Coloring (Fin M)) => (c v).val) heq
    exact hv
  · intro C _
    refine ⟨fun v => (C v).val, ?_, ?_⟩
    · rw [mem_listColorings]
      refine ⟨fun v => Finset.mem_range.mpr (C v).isLt, fun u v hadj h => ?_⟩
      exact C.valid hadj (Fin.ext h)
    · ext v
      rfl

/-! ### Lemma 0: Basic Coloring Identities -/

/-- Monotonicity of `listColorCount` with respect to pointwise list inclusion. -/
theorem listColorCount_mono {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L₁ L₂ : V → Finset α}
    (h : ∀ v, L₁ v ⊆ L₂ v) :
    listColorCount G L₁ ≤ listColorCount G L₂ := by
  apply Finset.card_le_card
  intro f hf
  rw [mem_listColorings] at hf ⊢
  exact ⟨fun v => h v (hf.1 v), hf.2⟩

/-- `P(G, L)` is bounded above by the product of list sizes. -/
theorem listColorCount_le_prod {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) :
    listColorCount G L ≤ ∏ v : V, (L v).card := by
  unfold listColorCount listColorings
  calc
    ((Fintype.piFinset L).filter _).card ≤ (Fintype.piFinset L).card := Finset.card_filter_le _ _
    _ = ∏ v : V, (L v).card := Fintype.card_piFinset L

/-- `P(G, M) ≤ M ^ |V|`. -/
theorem chromPolyCount_le_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) :
    chromPolyCount G M ≤ M ^ Fintype.card V := by
  unfold chromPolyCount
  calc
    listColorCount G (fun _ => Finset.range M)
        ≤ ∏ _v : V, (Finset.range M).card := listColorCount_le_prod G _
    _ = M ^ Fintype.card V := by simp

/-- On an empty vertex type, there is exactly one proper `L`-coloring. -/
theorem listColorCount_eq_one_of_isEmpty {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) :
    listColorCount G L = 1 := by
  unfold listColorCount listColorings
  have huniv : (Fintype.piFinset L).filter (fun f => ∀ u v, G.Adj u v → f u ≠ f v) =
      {isEmptyElim} := by
    ext f
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _
      funext v
      exact isEmptyElim v
    · rintro rfl
      exact ⟨fun v => isEmptyElim v, fun u => isEmptyElim u⟩
  rw [huniv, Finset.card_singleton]

/-- On a nonempty vertex type, `P(G, 0) = 0`. -/
theorem chromPolyCount_zero_of_nonempty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    chromPolyCount G 0 = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  unfold chromPolyCount listColorCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have := (mem_listColorings.mp hf).1 v₀
  simp at this

/-- For any constant list assignment `fun _ => R` with `R.card = M`,
`listColorCount G (fun _ => R) = chromPolyCount G M`. -/
theorem listColorCount_const_eq_chromPolyCount {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset α) {M : ℕ}
    (hR : R.card = M) :
    listColorCount G (fun _ => R) = chromPolyCount G M := by
  unfold chromPolyCount listColorCount
  let e : {x // x ∈ R} ≃ Fin M := R.equivFinOfCardEq hR
  refine Finset.card_bij
    (fun (f : V → α) (hf : f ∈ listColorings G (fun _ => R)) =>
      fun v => (e ⟨f v, (mem_listColorings.mp hf).1 v⟩).val)
    ?_ ?_ ?_
  · intro f hf
    rw [mem_listColorings] at hf ⊢
    refine ⟨fun v => Finset.mem_range.mpr (e ⟨f v, hf.1 v⟩).isLt, fun u v hadj hval => ?_⟩
    have heq : (⟨f u, hf.1 u⟩ : {x // x ∈ R}) = ⟨f v, hf.1 v⟩ := e.injective (Fin.ext hval)
    exact hf.2 u v hadj (congrArg Subtype.val heq)
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [mem_listColorings] at hf₁ hf₂
    funext v
    have hval := congrFun heq v
    have hsub : (⟨f₁ v, hf₁.1 v⟩ : {x // x ∈ R}) = ⟨f₂ v, hf₂.1 v⟩ := e.injective (Fin.ext hval)
    exact congrArg Subtype.val hsub
  · intro g hg
    rw [mem_listColorings] at hg
    refine ⟨fun v => (e.symm ⟨g v, Finset.mem_range.mp (hg.1 v)⟩).val, ?_, ?_⟩
    · rw [mem_listColorings]
      refine ⟨fun v => (e.symm ⟨g v, Finset.mem_range.mp (hg.1 v)⟩).property,
        fun u v hadj hval => ?_⟩
      have hsub : e.symm ⟨g u, Finset.mem_range.mp (hg.1 u)⟩ =
          e.symm ⟨g v, Finset.mem_range.mp (hg.1 v)⟩ := Subtype.ext hval
      have hfin := e.symm.injective hsub
      exact hg.2 u v hadj (congrArg Fin.val hfin)
    · funext v
      simp

/-- If `R ⊆ L v` for all `v` and `R.card = M`, then `chromPolyCount G M ≤ listColorCount G L`. -/
theorem chromPolyCount_le_listColorCount_of_subset {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α)
    (R : Finset α) {M : ℕ} (hR : R.card = M) (hsub : ∀ v, R ⊆ L v) :
    chromPolyCount G M ≤ listColorCount G L := by
  rw [← listColorCount_const_eq_chromPolyCount G R hR]
  exact listColorCount_mono hsub

/-- Shrinking any list assignment with sizes `≥ m` to an exact `m`-assignment. -/
theorem exists_sub_assignment_card_eq {V α : Type*} (L : V → Finset α) {m : ℕ}
    (h : ∀ v, m ≤ (L v).card) :
    ∃ L' : V → Finset α, (∀ v, L' v ⊆ L v) ∧ (∀ v, (L' v).card = m) := by
  have hex : ∀ v, ∃ s ⊆ L v, s.card = m := fun v => Finset.exists_subset_card_eq (h v)
  exact ⟨fun v => (hex v).choose, fun v => (hex v).choose_spec.1, fun v => (hex v).choose_spec.2⟩

/-- Lemma 0(3): Restriction bound `P(G, M) ≤ P(G[A], M) * M ^ |Aᶜ|` for any `A : Finset V`. -/
theorem chromPolyCount_le_induce_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (M : ℕ) :
    chromPolyCount G M ≤
      chromPolyCount (G.induce (A : Set V)) M * M ^ (Aᶜ).card := by
  unfold chromPolyCount listColorCount
  have hcard_prod :
      (listColorings (G.induce (A : Set V)) (fun _ => Finset.range M) ×ˢ
        Fintype.piFinset (fun _ : {v // v ∈ Aᶜ} => Finset.range M)).card =
      (listColorings (G.induce (A : Set V)) (fun _ => Finset.range M)).card * M ^ (Aᶜ).card := by
    rw [Finset.card_product, Fintype.card_piFinset]
    simp
  rw [← hcard_prod]
  refine Finset.card_le_card_of_injOn
    (fun (f : V → ℕ) => (fun (a : {v // v ∈ A}) => f a.1, fun (b : {v // v ∈ Aᶜ}) => f b.1))
    ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, mem_listColorings] at hf
    rw [Finset.mem_coe, Finset.mem_product, mem_listColorings, Fintype.mem_piFinset]
    refine ⟨⟨fun a => hf.1 a.1, fun u v hadj => hf.2 u.1 v.1 hadj⟩, fun b => hf.1 b.1⟩
  · intro f₁ _ f₂ _ heq
    rcases Prod.mk.inj heq with ⟨hA, hAc⟩
    funext v
    by_cases hv : v ∈ A
    · exact congrFun hA ⟨v, hv⟩
    · exact congrFun hAc ⟨v, Finset.mem_compl.mpr hv⟩

/-! ### Complete Graph `K_p` Coloring Counts -/

/-- Any proper list coloring of the complete graph `⊤` on `Fin p` is injective. -/
theorem clique_coloring_injective {p : ℕ} {α : Type*} [DecidableEq α]
    {L : Fin p → Finset α} {φ : Fin p → α}
    (hφ : φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) L) :
    Function.Injective φ := by
  intro i j hij
  by_contra hne
  exact (mem_listColorings.mp hφ).2 i j hne hij

/-- Any proper list coloring of `K_p` uses exactly `p` distinct colors. -/
theorem clique_coloring_card_image {p : ℕ} {α : Type*} [DecidableEq α]
    {L : Fin p → Finset α} {φ : Fin p → α}
    (hφ : φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) L) :
    (Finset.univ.image φ).card = p := by
  rw [Finset.card_image_of_injective _ (clique_coloring_injective hφ), Finset.card_fin]

/-- Lemma 0(1): For any `(p + m)`-or-larger list assignment `L` on `K_p`,
`P(K_p, L) ≥ (p + m)_p`. -/
theorem clique_listColorCount_ge :
    ∀ (p m : ℕ) {α : Type*} [DecidableEq α] (L : Fin p → Finset α),
      (∀ u, p + m ≤ (L u).card) →
      Nat.descFactorial (p + m) p ≤ listColorCount (⊤ : SimpleGraph (Fin p)) L
  | 0, m, _, _, L, _ => by
    simp [Nat.descFactorial_zero, listColorCount_eq_one_of_isEmpty]
  | p + 1, m, α, _, L, hL => by
    have hstep : Nat.descFactorial (p + 1 + m) (p + 1) =
        (p + 1 + m) * Nat.descFactorial (p + m) p := by
      have h1 : p + 1 + m = (p + m) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
    rw [hstep]
    -- Partition colorings of K_{p+1} by the color c = φ 0
    have hsplit :
        listColorCount (⊤ : SimpleGraph (Fin (p + 1))) L =
          ∑ c ∈ L 0, listColorCount (⊤ : SimpleGraph (Fin p)) (fun i => (L i.succ).erase c) := by
      unfold listColorCount
      rw [← Finset.card_sigma]
      symm
      refine Finset.card_bij
        (fun (x : (c : α) × (Fin p → α)) _ => Fin.cons x.1 x.2) ?_ ?_ ?_
      · intro ⟨c, ψ⟩ hx
        simp only [Finset.mem_sigma, mem_listColorings] at hx ⊢
        rcases hx with ⟨hc, hψ⟩
        refine ⟨fun i => Fin.cases hc (fun j => Finset.mem_of_mem_erase (hψ.1 j)) i,
          fun u v => ?_⟩
        refine Fin.cases ?_ (fun u' => ?_) u
        · refine Fin.cases (fun h => absurd rfl h) (fun v' _ => ?_) v
          simpa using (Finset.ne_of_mem_erase (hψ.1 v')).symm
        · refine Fin.cases (fun _ => ?_) (fun v' h => ?_) v
          · simpa using Finset.ne_of_mem_erase (hψ.1 u')
          · exact hψ.2 u' v' (fun h' => h (congrArg Fin.succ h'))
      · intro ⟨c₁, ψ₁⟩ _ ⟨c₂, ψ₂⟩ _ heq
        have hc : c₁ = c₂ := by simpa using congrFun heq 0
        have hψ : ψ₁ = ψ₂ := by
          funext j
          simpa using congrFun heq j.succ
        cases hc; cases hψ; rfl
      · intro φ hφ
        rw [mem_listColorings] at hφ
        refine ⟨⟨φ 0, fun j => φ j.succ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, mem_listColorings]
          refine ⟨hφ.1 0, fun j => ?_, fun u v huv => hφ.2 u.succ v.succ (Fin.succ_injective _ |>.ne huv)⟩
          exact Finset.mem_erase.mpr ⟨(hφ.2 0 j.succ (Fin.succ_ne_zero j).symm).symm, hφ.1 j.succ⟩
        · funext i
          refine Fin.cases rfl (fun j => rfl) i
    rw [hsplit]
    have hterm : ∀ c ∈ L 0,
        Nat.descFactorial (p + m) p ≤
          listColorCount (⊤ : SimpleGraph (Fin p)) (fun i => (L i.succ).erase c) := by
      intro c _
      apply clique_listColorCount_ge p m
      intro i
      have hcard := hL i.succ
      have herase : (L i.succ).card - 1 ≤ ((L i.succ).erase c).card := Finset.pred_card_le_card_erase
      omega
    calc
      (p + 1 + m) * Nat.descFactorial (p + m) p
          ≤ (L 0).card * Nat.descFactorial (p + m) p := Nat.mul_le_mul_right _ (hL 0)
      _ = ∑ _c ∈ L 0, Nat.descFactorial (p + m) p := by simp
      _ ≤ ∑ c ∈ L 0, listColorCount (⊤ : SimpleGraph (Fin p)) (fun i => (L i.succ).erase c) :=
        Finset.sum_le_sum hterm

/-- Exact chromatic polynomial count of `K_p` at `p + m`: `(p + m)_p`. -/
theorem clique_chromPolyCount_add :
    ∀ (p m : ℕ), chromPolyCount (⊤ : SimpleGraph (Fin p)) (p + m) = Nat.descFactorial (p + m) p
  | 0, m => by
    simp [chromPolyCount, Nat.descFactorial_zero, listColorCount_eq_one_of_isEmpty]
  | p + 1, m => by
    have hstep : Nat.descFactorial (p + 1 + m) (p + 1) =
        (p + 1 + m) * Nat.descFactorial (p + m) p := by
      have h1 : p + 1 + m = (p + m) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
    rw [hstep]
    unfold chromPolyCount
    have hsplit :
        listColorCount (⊤ : SimpleGraph (Fin (p + 1))) (fun _ => Finset.range (p + 1 + m)) =
          ∑ c ∈ Finset.range (p + 1 + m),
            listColorCount (⊤ : SimpleGraph (Fin p)) (fun _ => (Finset.range (p + 1 + m)).erase c) := by
      unfold listColorCount
      rw [← Finset.card_sigma]
      symm
      refine Finset.card_bij
        (fun (x : (c : ℕ) × (Fin p → ℕ)) _ => Fin.cons x.1 x.2) ?_ ?_ ?_
      · intro ⟨c, ψ⟩ hx
        simp only [Finset.mem_sigma, mem_listColorings] at hx ⊢
        rcases hx with ⟨hc, hψ⟩
        refine ⟨fun i => Fin.cases hc (fun j => Finset.mem_of_mem_erase (hψ.1 j)) i,
          fun u v => ?_⟩
        refine Fin.cases ?_ (fun u' => ?_) u
        · refine Fin.cases (fun h => absurd rfl h) (fun v' _ => ?_) v
          simpa using (Finset.ne_of_mem_erase (hψ.1 v')).symm
        · refine Fin.cases (fun _ => ?_) (fun v' h => ?_) v
          · simpa using Finset.ne_of_mem_erase (hψ.1 u')
          · exact hψ.2 u' v' (fun h' => h (congrArg Fin.succ h'))
      · intro ⟨c₁, ψ₁⟩ _ ⟨c₂, ψ₂⟩ _ heq
        have hc : c₁ = c₂ := by simpa using congrFun heq 0
        have hψ : ψ₁ = ψ₂ := by
          funext j
          simpa using congrFun heq j.succ
        cases hc; cases hψ; rfl
      · intro φ hφ
        rw [mem_listColorings] at hφ
        refine ⟨⟨φ 0, fun j => φ j.succ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, mem_listColorings]
          refine ⟨hφ.1 0, fun j => ?_, fun u v huv => hφ.2 u.succ v.succ (Fin.succ_injective _ |>.ne huv)⟩
          exact Finset.mem_erase.mpr ⟨(hφ.2 0 j.succ (Fin.succ_ne_zero j).symm).symm, hφ.1 j.succ⟩
        · funext i
          refine Fin.cases rfl (fun j => rfl) i
    rw [hsplit]
    have hterm : ∀ c ∈ Finset.range (p + 1 + m),
        listColorCount (⊤ : SimpleGraph (Fin p)) (fun _ => (Finset.range (p + 1 + m)).erase c) =
          Nat.descFactorial (p + m) p := by
      intro c hc
      have hcard : ((Finset.range (p + 1 + m)).erase c).card = p + m := by
        rw [Finset.card_erase_of_mem hc, Finset.card_range]
        omega
      rw [listColorCount_const_eq_chromPolyCount _ _ hcard, clique_chromPolyCount_add p m]
    rw [Finset.sum_congr rfl hterm]
    simp

/-- Lemma 0(2): Join decomposition of `listColorCount (joinComplete p G) L`. -/
theorem listColorCount_joinComplete {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (p : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (L : (Fin p ⊕ V) → Finset α) :
    listColorCount (joinComplete p G) L =
      ∑ φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) (L ∘ Sum.inl),
        listColorCount G (fun v => L (.inr v) \ Finset.univ.image φ) := by
  unfold listColorCount
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij
    (fun (x : (φ : Fin p → α) × (V → α)) _ => Sum.elim x.1 x.2) ?_ ?_ ?_
  · intro ⟨φ, ψ⟩ hx
    simp only [Finset.mem_sigma, mem_listColorings] at hx ⊢
    rcases hx with ⟨hφ, hψ⟩
    refine ⟨fun w => Sum.casesOn w (fun i => hφ.1 i) (fun v => (Finset.mem_sdiff.mp (hψ.1 v)).1),
      fun u v hadj => ?_⟩
    cases u with
    | inl i =>
      cases v with
      | inl j => exact hφ.2 i j hadj
      | inr b =>
        have hnotmem := (Finset.mem_sdiff.mp (hψ.1 b)).2
        intro heq
        exact hnotmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    | inr a =>
      cases v with
      | inl j =>
        have hnotmem := (Finset.mem_sdiff.mp (hψ.1 a)).2
        intro heq
        exact hnotmem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
      | inr b => exact hψ.2 a b hadj
  · intro ⟨φ₁, ψ₁⟩ _ ⟨φ₂, ψ₂⟩ _ heq
    have hφ : φ₁ = φ₂ := by
      funext i
      simpa using congrFun heq (.inl i)
    have hψ : ψ₁ = ψ₂ := by
      funext v
      simpa using congrFun heq (.inr v)
    cases hφ; cases hψ; rfl
  · intro f hf
    rw [mem_listColorings] at hf
    refine ⟨⟨f ∘ Sum.inl, f ∘ Sum.inr⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_listColorings]
      refine ⟨⟨fun i => hf.1 (.inl i), fun i j hij => hf.2 (.inl i) (.inl j) hij⟩,
        ⟨fun v => ?_, fun a b hab => hf.2 (.inr a) (.inr b) hab⟩⟩
      rw [Finset.mem_sdiff]
      refine ⟨hf.1 (.inr v), ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hf.2 (.inl i) (.inr v) trivial hi
    · funext w
      cases w <;> rfl

/-- Exact chromatic polynomial count of `K_p ∨ G` at `p + m`: `(p + m)_p * P(G, m)`. -/
theorem chromPolyCount_joinComplete_add {V : Type*} [Fintype V] [DecidableEq V]
    (p m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    chromPolyCount (joinComplete p G) (p + m) =
      Nat.descFactorial (p + m) p * chromPolyCount G m := by
  unfold chromPolyCount
  rw [listColorCount_joinComplete]
  have hterm : ∀ φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) (fun _ => Finset.range (p + m)),
      listColorCount G (fun _ => Finset.range (p + m) \ Finset.univ.image φ) =
        chromPolyCount G m := by
    intro φ hφ
    have hsub : Finset.univ.image φ ⊆ Finset.range (p + m) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (mem_listColorings.mp hφ).1 i
    have hcard : (Finset.range (p + m) \ Finset.univ.image φ).card = m := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, clique_coloring_card_image hφ]
      omega
    exact listColorCount_const_eq_chromPolyCount G _ hcard
  dsimp only [Function.comp_def]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  change listColorCount (⊤ : SimpleGraph (Fin p)) (fun _ => Finset.range (p + m)) *
      chromPolyCount G m = _
  rw [show listColorCount (⊤ : SimpleGraph (Fin p)) (fun _ => Finset.range (p + m)) =
      chromPolyCount (⊤ : SimpleGraph (Fin p)) (p + m) from rfl,
    clique_chromPolyCount_add]
  rfl

/-- When `M < p`, `K_p ∨ G` has no proper `M`-colorings. -/
theorem chromPolyCount_joinComplete_lt {V : Type*} [Fintype V] [DecidableEq V]
    {p M : ℕ} (hM : M < p) (G : SimpleGraph V) [DecidableRel G.Adj] :
    chromPolyCount (joinComplete p G) M = 0 := by
  unfold chromPolyCount listColorCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_listColorings] at hf
  have hinj : Function.Injective (fun i : Fin p => f (.inl i)) := by
    intro i j hij
    by_contra hne
    exact hf.2 (.inl i) (.inl j) hne hij
  have hsub : Finset.univ.image (fun i : Fin p => f (.inl i)) ⊆ Finset.range M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hf.1 (.inl i)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_range] at hle
  omega

/-! ### Module A: Join Preservation -/

/-- **Lemma A (Join Preservation):** If `P(G, L') ≥ P(G, m)` for every `m`-assignment `L'`
of `G`, then `P(K_p ∨ G, L) ≥ P(K_p ∨ G, p + m)` for every `p` and every `(p + m)`-assignment
`L` of `K_p ∨ G`. -/
theorem join_preserve {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p m : ℕ)
    (hG : ∀ L' : V → Finset α, (∀ v, (L' v).card = m) →
      chromPolyCount G m ≤ listColorCount G L')
    (L : (Fin p ⊕ V) → Finset α) (hL : ∀ w, (L w).card = p + m) :
    chromPolyCount (joinComplete p G) (p + m) ≤ listColorCount (joinComplete p G) L := by
  rw [chromPolyCount_joinComplete_add, listColorCount_joinComplete]
  have hterm : ∀ φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) (L ∘ Sum.inl),
      chromPolyCount G m ≤ listColorCount G (fun v => L (.inr v) \ Finset.univ.image φ) := by
    intro φ hφ
    have hge : ∀ v, m ≤ (L (.inr v) \ Finset.univ.image φ).card := by
      intro v
      have h1 : (L (.inr v)).card - (Finset.univ.image φ).card ≤
          (L (.inr v) \ Finset.univ.image φ).card := Finset.le_card_sdiff _ _
      rw [hL (.inr v), clique_coloring_card_image hφ] at h1
      omega
    obtain ⟨L', hsub, hcard⟩ := exists_sub_assignment_card_eq _ hge
    exact le_trans (hG L' hcard) (listColorCount_mono hsub)
  calc
    Nat.descFactorial (p + m) p * chromPolyCount G m
        ≤ listColorCount (⊤ : SimpleGraph (Fin p)) (L ∘ Sum.inl) * chromPolyCount G m := by
          apply Nat.mul_le_mul_right
          exact clique_listColorCount_ge p m (L ∘ Sum.inl) (fun u => (hL (.inl u)).ge)
    _ = ∑ _φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) (L ∘ Sum.inl), chromPolyCount G m := by
          simp [listColorCount]
    _ ≤ ∑ φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) (L ∘ Sum.inl),
          listColorCount G (fun v => L (.inr v) \ Finset.univ.image φ) :=
        Finset.sum_le_sum hterm

end OpenMathProof.AllredMudrock
