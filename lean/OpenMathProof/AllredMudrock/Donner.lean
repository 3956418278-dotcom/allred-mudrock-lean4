import OpenMathProof.AllredMudrock.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Module B: Self-Contained Donner Threshold (`donner_threshold`)

We prove via inclusion-exclusion over edge subsets `F ⊆ E(G)` and a connected-component
cut-edge bound that for every finite simple graph `G` with `e = |E(G)|` edges,
every `m ≥ 2 ^ (e + 1)`, and every `m`-assignment `L` of `G`:
`chromPolyCount G m ≤ listColorCount G L`.
-/

namespace OpenMathProof.AllredMudrock

open scoped BigOperators

/-! ### Helper Lemmas -/

/-- Alternating sum over the powerset of a finite set `S`: `∑_{F ⊆ S} (-1)^|F| = [S = ∅]`. -/
private lemma sum_powerset_neg_one_pow {β : Type*} [DecidableEq β] (S : Finset β) :
    ∑ F ∈ S.powerset, (-1 : ℤ) ^ F.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · simp only [Finset.insert_ne_empty, ↓reduceIte]
      have hcard : ∀ F ∈ S.powerset, (insert a F).card = F.card + 1 := fun F hF =>
        Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hF h))
      have himg :
          ∑ F ∈ S.powerset, (-1 : ℤ) ^ (insert a F).card =
            - ∑ F ∈ S.powerset, (-1 : ℤ) ^ F.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [hcard F hF, pow_succ]
        omega
      rw [himg]
      omega
    · intro x hx y hy hxy
      have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
      have := congrArg (fun s => Finset.erase s a) hxy
      simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))

/-- Product telescoping bound in `ℕ`: for `a : ι → ℕ` with `∀ i ∈ s, a i ≤ m` and `s.Nonempty`,
`m ^ s.card - ∏ i ∈ s, a i ≤ m ^ (s.card - 1) * ∑ i ∈ s, (m - a i)`. -/
private lemma pow_sub_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) (m : ℕ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, a i ≤ m) :
    m ^ s.card - ∏ i ∈ s, a i ≤ m ^ (s.card - 1) * ∑ i ∈ s, (m - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, Finset.sum_insert hx]
    by_cases hse : s = ∅
    · subst hse
      simp
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
      have ha_s : ∀ i ∈ s, a i ≤ m := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have hax : a x ≤ m := ha x (Finset.mem_insert_self x s)
      have ih_s := ih hsne ha_s
      have hprod_le : ∏ i ∈ s, a i ≤ m ^ s.card := by
        calc
          ∏ i ∈ s, a i ≤ ∏ _i ∈ s, m := Finset.prod_le_prod ha_s
          _ = m ^ s.card := by simp
      have hcard_pos : 1 ≤ s.card := Finset.one_le_card.mpr hsne
      have hpow_split : m ^ s.card = m * m ^ (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
      -- m^(s.card+1) - a x * P = (m - a x) * m^s.card + a x * (m^s.card - P)
      -- ≤ (m - a x) * m^s.card + m * (m^(s.card - 1) * ∑ (m - a i))
      -- = m^s.card * ((m - a x) + ∑ (m - a i))
      have hstep1 :
          m ^ (s.card + 1) - a x * ∏ i ∈ s, a i =
            (m - a x) * m ^ s.card + a x * (m ^ s.card - ∏ i ∈ s, a i) := by
        have haxP : a x * ∏ i ∈ s, a i ≤ a x * m ^ s.card := Nat.mul_le_mul_left _ hprod_le
        have h1 : a x * ∏ i ∈ s, a i + a x * (m ^ s.card - ∏ i ∈ s, a i) = a x * m ^ s.card := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hprod_le]
        have h2 : a x * m ^ s.card + (m - a x) * m ^ s.card = m ^ (s.card + 1) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hax, pow_succ']
        omega
      have hstep2 :
          a x * (m ^ s.card - ∏ i ∈ s, a i) ≤
            m ^ s.card * ∑ i ∈ s, (m - a i) := by
        calc
          a x * (m ^ s.card - ∏ i ∈ s, a i)
              ≤ m * (m ^ s.card - ∏ i ∈ s, a i) := Nat.mul_le_mul_right _ hax
          _ ≤ m * (m ^ (s.card - 1) * ∑ i ∈ s, (m - a i)) := Nat.mul_le_mul_left _ ih_s
          _ = (m * m ^ (s.card - 1)) * ∑ i ∈ s, (m - a i) := (mul_assoc _ _ _).symm
          _ = m ^ s.card * ∑ i ∈ s, (m - a i) := by rw [← hpow_split]
      rw [Nat.add_sub_cancel, hstep1, mul_add, mul_comm (m ^ s.card) (m - a x)]
      exact Nat.add_le_add_left hstep2 _

/-- Boolean check whether `f` assigns the same color to both endpoints of an edge `e : Sym2 V`. -/
private def edgeMono {V α : Type*} [DecidableEq α] (f : V → α) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (f u = f v), fun _ _ => by simp [eq_comm]⟩

@[simp]
private lemma edgeMono_mk {V α : Type*} [DecidableEq α] (f : V → α) (u v : V) :
    edgeMono f s(u, v) = decide (f u = f v) := rfl

private def badSet {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (L : V → Finset α) (F : Finset (Sym2 V)) : Finset (V → α) :=
  (Fintype.piFinset L).filter (fun f => ∀ e ∈ F, edgeMono f e = true)

private def edgeInterCard {V α : Type*} [DecidableEq α] (L : V → Finset α) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => (L u ∩ L v).card, fun u v => by dsimp only; rw [Finset.inter_comm]⟩

@[simp]
private lemma edgeInterCard_mk {V α : Type*} [DecidableEq α] (L : V → Finset α) (u v : V) :
    edgeInterCard L s(u, v) = (L u ∩ L v).card := rfl

private def edgeSymmDiff {V α : Type*} [DecidableEq α] (L : V → Finset α) : Sym2 V → Finset α :=
  Sym2.lift ⟨fun u v => symmDiff (L u) (L v), fun _ _ => symmDiff_comm _ _⟩

@[simp]
private lemma edgeSymmDiff_mk {V α : Type*} [DecidableEq α] (L : V → Finset α) (u v : V) :
    edgeSymmDiff L s(u, v) = symmDiff (L u) (L v) := rfl

private lemma card_edgeSymmDiff {V α : Type*} [DecidableEq α] {m : ℕ}
    (L : V → Finset α) (hL : ∀ v, (L v).card = m) (e : Sym2 V) :
    (edgeSymmDiff L e).card = 2 * (m - edgeInterCard L e) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeSymmDiff_mk, edgeInterCard_mk]
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
    · have h1 := Finset.card_sdiff_add_card_inter (L u) (L v)
      have h2 := Finset.card_sdiff_add_card_inter (L v) (L u)
      rw [hL u] at h1
      rw [Finset.inter_comm (L v) (L u), hL v] at h2
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1

/-- Inclusion-exclusion identity for `listColorCount G L` in `ℤ`. -/
private lemma listColorCount_eq_sum_powerset {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) :
    (listColorCount G L : ℤ) =
      ∑ F ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ F.card * ((badSet L F).card : ℤ) := by
  have h1 :
      ∑ F ∈ G.edgeFinset.powerset, (-1 : ℤ) ^ F.card * ((badSet L F).card : ℤ) =
        ∑ F ∈ G.edgeFinset.powerset,
          ∑ f ∈ Fintype.piFinset L,
            if (∀ e ∈ F, edgeMono f e = true) then (-1 : ℤ) ^ F.card else 0 := by
    refine Finset.sum_congr rfl fun F _ => ?_
    unfold badSet
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  have h2 : ∀ f ∈ Fintype.piFinset L,
      (∑ F ∈ G.edgeFinset.powerset,
          if (∀ e ∈ F, edgeMono f e = true) then (-1 : ℤ) ^ F.card else 0) =
        if (∀ u v, G.Adj u v → f u ≠ f v) then 1 else 0 := by
    intro f _
    let M : Finset (Sym2 V) := G.edgeFinset.filter (fun e => edgeMono f e = true)
    have hsub :
        (∑ F ∈ G.edgeFinset.powerset,
            if (∀ e ∈ F, edgeMono f e = true) then (-1 : ℤ) ^ F.card else 0) =
          ∑ F ∈ M.powerset, (-1 : ℤ) ^ F.card := by
      rw [← Finset.sum_filter]
      congr 1
      ext F
      simp only [Finset.mem_filter, Finset.mem_powerset, M]
      constructor
      · rintro ⟨hFG, hmono⟩ e he
        exact Finset.mem_filter.mpr ⟨hFG he, hmono e he⟩
      · intro hFM
        exact ⟨fun e he => (Finset.mem_filter.mp (hFM he)).1,
               fun e he => (Finset.mem_filter.mp (hFM he)).2⟩
    rw [hsub, sum_powerset_neg_one_pow]
    have hiff : M = ∅ ↔ ∀ u v, G.Adj u v → f u ≠ f v := by
      rw [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h u v hadj heq
        have hmem : s(u, v) ∈ M := by
          simp [M, SimpleGraph.mem_edgeFinset, hadj, heq]
        exact h _ hmem
      · intro h e he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [M, Finset.mem_filter, SimpleGraph.mem_edgeFinset, edgeMono_mk,
            decide_eq_true_eq] at he
          exact h u v he.1 he.2
    by_cases hp : ∀ u v, G.Adj u v → f u ≠ f v
    · rw [hiff.mpr hp]
      simp
      exact hp
    · have hMne : M ≠ ∅ := fun h => hp (hiff.mp h)
      simp [hp, hMne]
  rw [Finset.sum_congr rfl h2]
  unfold listColorCount listColorings
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

/-- Exact count of `badSet L {s(u, v)}` for a single non-loop edge `s(u, v)` (`u ≠ v`). -/
private lemma card_badSet_singleton {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    {m : ℕ} (L : V → Finset α) (hL : ∀ v, (L v).card = m) {u v : V} (huv : u ≠ v) :
    (badSet L {s(u, v)}).card = (L u ∩ L v).card * m ^ (Fintype.card V - 2) := by
  let rest : Finset V := (Finset.univ.erase u).erase v
  have hrest_card : rest.card = Fintype.card V - 2 := by
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    omega
  have hprod :
      ((L u ∩ L v) ×ˢ Fintype.piFinset (fun w : {x // x ∈ rest} => L w.1)).card =
        (L u ∩ L v).card * m ^ (Fintype.card V - 2) := by
    rw [Finset.card_product, Fintype.card_piFinset]
    simp [hL, hrest_card]
  rw [← hprod]
  refine Finset.card_bij
    (fun (f : V → α) _ => (f u, fun (w : {x // x ∈ rest}) => f w.1)) ?_ ?_ ?_
  · intro f hf
    simp only [badSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
      forall_eq, edgeMono_mk, decide_eq_true_eq] at hf
    rw [Finset.mem_product, Finset.mem_inter, Fintype.mem_piFinset]
    exact ⟨⟨hf.1 u, hf.2 ▸ hf.1 v⟩, fun w => hf.1 w.1⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [badSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
      forall_eq, edgeMono_mk, decide_eq_true_eq] at hf₁ hf₂
    rcases Prod.mk.inj heq with ⟨hu_eq, hrest_eq⟩
    funext x
    by_cases hxu : x = u
    · subst hxu; exact hu_eq
    · by_cases hxv : x = v
      · subst hxv; exact hf₁.2.symm.trans (hu_eq.trans hf₂.2)
      · have hx : x ∈ rest :=
          Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
        exact congrFun hrest_eq ⟨x, hx⟩
  · intro ⟨c, g⟩ hcg
    rw [Finset.mem_product, Finset.mem_inter, Fintype.mem_piFinset] at hcg
    let f : V → α := fun x =>
      if hx : x ∈ rest then g ⟨x, hx⟩ else c
    refine ⟨f, ?_, ?_⟩
    · simp only [badSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
        forall_eq, edgeMono_mk, decide_eq_true_eq]
      have hu_not : u ∉ rest := by simp [rest]
      have hv_not : v ∉ rest := by simp [rest]
      refine ⟨fun x => ?_, by simp [f, hu_not, hv_not]⟩
      by_cases hx : x ∈ rest
      · simp only [f, hx, ↓reduceDIte]
        exact hcg.2 ⟨x, hx⟩
      · simp only [f, hx, ↓reduceDIte]
        simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hx
        by_cases hxv : x = v
        · subst hxv; exact hcg.1.2
        · have hxu := hx hxv
          subst hxu; exact hcg.1.1
    · have hu_not : u ∉ rest := by simp [rest]
      refine Prod.ext (by simp [f, hu_not]) ?_
      funext w
      simp [f, w.2]

/-- Walk cut lemma: along a walk in `H` from `u` to `v`, if `x ∈ L u` and `x ∉ L v`,
some edge along the walk has `x` in the symmetric difference of its endpoints' lists. -/
private lemma exists_edge_symmDiff_of_walk {V α : Type*} [DecidableEq α]
    {H : SimpleGraph V} (L : V → Finset α) {u v : V} (p : H.Walk u v) {x : α}
    (hu : x ∈ L u) (hv : x ∉ L v) :
    ∃ a b : V, H.Adj a b ∧ H.Reachable u a ∧ x ∈ symmDiff (L a) (L b) := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab p' ih =>
    by_cases hb : x ∈ L b
    · obtain ⟨y, z, hyz, hby, hsd⟩ := ih hb hv
      exact ⟨y, z, hyz, hab.reachable.trans hby, hsd⟩
    · exact ⟨a, b, hab, SimpleGraph.Reachable.refl a,
        Finset.mem_symmDiff.mpr (Or.inl ⟨hu, hb⟩)⟩

private lemma eq_of_walk_mono {V β : Type*} [DecidableEq β]
    {F : Finset (Sym2 V)} {H : SimpleGraph V}
    (hH_adj : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ F)
    {f : V → β} (hf : ∀ ed ∈ F, edgeMono f ed = true)
    {u v : V} (p : H.Walk u v) : f u = f v := by
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have hmono := hf s(a, b) ((hH_adj a b).mp hab)
    simp only [edgeMono_mk, decide_eq_true_eq] at hmono
    exact hmono.trans ih

/-- Connected-component common colors for `H = fromEdgeSet F`. -/
private noncomputable def compColors {V β : Type*} [DecidableEq β]
    (H : SimpleGraph V) (L' : V → Finset β) (c : H.ConnectedComponent) : Finset β := by
  classical
  exact (L' (Quot.out c)).filter (fun x => ∀ v : V, H.connectedComponentMk v = c → x ∈ L' v)

private lemma mem_compColors {V β : Type*} [DecidableEq β]
    (H : SimpleGraph V) (L' : V → Finset β) (c : H.ConnectedComponent) {x : β} :
    x ∈ compColors H L' c ↔ x ∈ L' (Quot.out c) ∧ ∀ v : V, H.connectedComponentMk v = c → x ∈ L' v := by
  classical
  simp [compColors]

private lemma compColors_subset {V β : Type*} [DecidableEq β]
    (H : SimpleGraph V) (L' : V → Finset β) (c : H.ConnectedComponent) :
    compColors H L' c ⊆ L' (Quot.out c) := fun _ hx => ((mem_compColors H L' c).mp hx).1

private lemma card_badSet_eq_prod_compColors {V β : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq β] (F : Finset (Sym2 V)) (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] [DecidableEq H.ConnectedComponent]
    (hH_adj : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ F) (L' : V → Finset β) :
    (badSet L' F).card = ∏ c : H.ConnectedComponent, (compColors H L' c).card := by
  classical
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij
    (fun (f : V → β) _ => fun c : H.ConnectedComponent => f (Quot.out c)) ?_ ?_ ?_
  · intro f hf
    simp only [badSet, Finset.mem_filter, Fintype.mem_piFinset] at hf
    rw [Fintype.mem_piFinset]
    intro c
    rw [mem_compColors]
    refine ⟨hf.1 (Quot.out c), fun v hv => ?_⟩
    have hreach : H.Reachable (Quot.out c) v :=
      SimpleGraph.ConnectedComponent.exact ((Quot.out_eq c).trans hv.symm)
    obtain ⟨p⟩ := hreach
    rw [eq_of_walk_mono hH_adj hf.2 p]
    exact hf.1 v
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [badSet, Finset.mem_filter, Fintype.mem_piFinset] at hf₁ hf₂
    funext v
    have hreach : H.Reachable v (Quot.out (H.connectedComponentMk v)) :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v)).symm
    obtain ⟨p⟩ := hreach
    rw [eq_of_walk_mono hH_adj hf₁.2 p, eq_of_walk_mono hH_adj hf₂.2 p]
    exact congrFun heq (H.connectedComponentMk v)
  · intro g hg
    rw [Fintype.mem_piFinset] at hg
    refine ⟨fun v => g (H.connectedComponentMk v), ?_, ?_⟩
    · simp only [badSet, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun v => ((mem_compColors H L' (H.connectedComponentMk v)).mp
        (hg (H.connectedComponentMk v))).2 v rfl, fun ed hed => ?_⟩
      induction ed using Sym2.ind with
      | _ u v =>
        simp only [edgeMono_mk, decide_eq_true_eq]
        have hadj : H.Adj u v := (hH_adj u v).mpr hed
        rw [SimpleGraph.ConnectedComponent.sound hadj.reachable]
    · funext c
      exact congrArg g (Quot.out_eq c)

/-- Substep 3iii: If `F` is a set of at least `2` non-loop edges, then `fromEdgeSet F`
has at most `|V| - 2` connected components. -/
private lemma card_connectedComponent_le_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] [DecidableEq H.ConnectedComponent]
    (hH_adj : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ F) (hF2 : 2 ≤ F.card) :
    Fintype.card H.ConnectedComponent ≤ Fintype.card V - 2 := by
  let compVerts : H.ConnectedComponent → Finset V := fun c =>
    Finset.univ.filter (fun v => H.connectedComponentMk v = c)
  have hpart : ∑ c : H.ConnectedComponent, (compVerts c).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ : Finset H.ConnectedComponent).biUnion compVerts = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compVerts, Finset.mem_filter]
        exact iff_true_intro ⟨H.connectedComponentMk v, rfl⟩
      rw [huniv, Finset.card_univ]
    · intro c₁ _ c₂ _ hne
      change Disjoint (compVerts c₁) (compVerts c₂)
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [compVerts, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hnonempty : ∀ c : H.ConnectedComponent, 1 ≤ (compVerts c).card := by
    intro c
    exact Finset.card_pos.mpr ⟨Quot.out c,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quot.out_eq c⟩⟩
  have hsum_excess :
      Fintype.card H.ConnectedComponent +
        ∑ c : H.ConnectedComponent, ((compVerts c).card - 1) = Fintype.card V := by
    have hpoint : ∀ c : H.ConnectedComponent, 1 + ((compVerts c).card - 1) = (compVerts c).card :=
      fun c => by have := hnonempty c; omega
    calc
      Fintype.card H.ConnectedComponent + ∑ c : H.ConnectedComponent, ((compVerts c).card - 1)
          = (∑ _c : H.ConnectedComponent, 1) +
              ∑ c : H.ConnectedComponent, ((compVerts c).card - 1) := by simp
      _ = ∑ c : H.ConnectedComponent, (1 + ((compVerts c).card - 1)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ c : H.ConnectedComponent, (compVerts c).card :=
          Finset.sum_congr rfl fun c _ => hpoint c
      _ = Fintype.card V := hpart
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hadj1 : H.Adj u₁ v₁ := (hH_adj u₁ v₁).mpr he₁
      have hadj2 : H.Adj u₂ v₂ := (hH_adj u₂ v₂).mpr he₂
      have huv1 : u₁ ≠ v₁ := H.ne_of_adj hadj1
      have huv2 : u₂ ≠ v₂ := H.ne_of_adj hadj2
      set c₁ := H.connectedComponentMk u₁
      set c₂ := H.connectedComponentMk u₂
      have hv1_c1 : H.connectedComponentMk v₁ = c₁ :=
        SimpleGraph.ConnectedComponent.sound hadj1.symm.reachable
      have hv2_c2 : H.connectedComponentMk v₂ = c₂ :=
        SimpleGraph.ConnectedComponent.sound hadj2.symm.reachable
      have hexcess_ge : 2 ≤ ∑ c : H.ConnectedComponent, ((compVerts c).card - 1) := by
        by_cases hc : c₁ = c₂
        · have hsub3 : ({u₁, v₁, u₂, v₂} : Finset V) ⊆ compVerts c₁ := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ w, ?_⟩
            rcases hw with rfl | rfl | rfl | rfl
            · rfl
            · exact hv1_c1
            · exact hc.symm
            · exact hv2_c2.trans hc.symm
          have h3 : 3 ≤ ({u₁, v₁, u₂, v₂} : Finset V).card := by
            by_cases hu2 : u₂ ≠ u₁ ∧ u₂ ≠ v₁
            · have hsub : ({u₁, v₁, u₂} : Finset V) ⊆ {u₁, v₁, u₂, v₂} := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                tauto
              have hc3 : ({u₁, v₁, u₂} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [hu2.2.symm]
                · simp [huv1, hu2.1.symm]
              exact hc3 ▸ Finset.card_le_card hsub
            · have hv2 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
                constructor <;> intro h <;> apply hne12
                · rcases not_and_or.mp hu2 with h1 | h1
                  · rw [not_not] at h1; exact absurd (h1.trans h.symm) huv2
                  · rw [not_not] at h1; rw [h1, h, Sym2.eq_swap]
                · rcases not_and_or.mp hu2 with h1 | h1
                  · rw [not_not] at h1; rw [h1, h]
                  · rw [not_not] at h1; exact absurd (h1.trans h.symm) huv2
              have hsub : ({u₁, v₁, v₂} : Finset V) ⊆ {u₁, v₁, u₂, v₂} := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
                tauto
              have hc3 : ({u₁, v₁, v₂} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [hv2.2.symm]
                · simp [huv1, hv2.1.symm]
              exact hc3 ▸ Finset.card_le_card hsub
          have hc1_ge : 3 ≤ (compVerts c₁).card := le_trans h3 (Finset.card_le_card hsub3)
          have hsingle := Finset.single_le_sum (f := fun c => (compVerts c).card - 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₁)
          omega
        · have hc1_ge : 2 ≤ (compVerts c₁).card := by
            have hsub : ({u₁, v₁} : Finset V) ⊆ compVerts c₁ := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ w, hw.elim (fun h => h ▸ rfl) (fun h => h ▸ hv1_c1)⟩
            have h2 : ({u₁, v₁} : Finset V).card = 2 := Finset.card_pair huv1
            exact h2 ▸ Finset.card_le_card hsub
          have hc2_ge : 2 ≤ (compVerts c₂).card := by
            have hsub : ({u₂, v₂} : Finset V) ⊆ compVerts c₂ := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ w, hw.elim (fun h => h ▸ rfl) (fun h => h ▸ hv2_c2)⟩
            have h2 : ({u₂, v₂} : Finset V).card = 2 := Finset.card_pair huv2
            exact h2 ▸ Finset.card_le_card hsub
          have hpair_le :
              ((compVerts c₁).card - 1) + ((compVerts c₂).card - 1) ≤
                ∑ c : H.ConnectedComponent, ((compVerts c).card - 1) := by
            have := Finset.sum_le_sum_of_subset (f := fun c => (compVerts c).card - 1)
              (Finset.subset_univ ({c₁, c₂} : Finset H.ConnectedComponent))
            rw [Finset.sum_pair hc] at this
            exact this
          omega
      omega

/-- **Theorem B (Donner Threshold):** For any finite simple graph `G` with `e = |E(G)|` edges,
every `m ≥ 2 ^ (e + 1)`, and every `m`-assignment `L` of `G`,
`chromPolyCount G m ≤ listColorCount G L`. -/
theorem donner_threshold {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ^ (G.edgeFinset.card + 1) ≤ m)
    (L : V → Finset α) (hL : ∀ v, (L v).card = m) :
    chromPolyCount G m ≤ listColorCount G L := by
  classical
  set n := Fintype.card V
  set e := G.edgeFinset.card
  -- Small orders n ≤ 2
  by_cases hn0 : n = 0
  · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    rw [chromPolyCount, listColorCount_eq_one_of_isEmpty, listColorCount_eq_one_of_isEmpty]
  by_cases hn1 : n = 1
  · haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hnoedge : ∀ L' : V → Finset α, (∀ v, (L' v).card = m) → listColorCount G L' = m := by
      intro L' hL'
      unfold listColorCount listColorings
      have hall : (Fintype.piFinset L').filter (fun f => ∀ u v, G.Adj u v → f u ≠ f v) =
          Fintype.piFinset L' := by
        rw [Finset.filter_eq_self]
        intro f _ u v hadj
        exact absurd (Subsingleton.elim u v) (G.ne_of_adj hadj)
      rw [hall, Fintype.card_piFinset]
      simp only [hL', Finset.prod_const, Finset.card_univ]
      change m ^ n = m
      rw [hn1, pow_one]
    have hconst : chromPolyCount G m = m := by
      unfold chromPolyCount listColorCount listColorings
      have hall : (Fintype.piFinset (fun _ : V => Finset.range m)).filter
          (fun f => ∀ u v, G.Adj u v → f u ≠ f v) =
          Fintype.piFinset (fun _ : V => Finset.range m) := by
        rw [Finset.filter_eq_self]
        intro f _ u v hadj
        exact absurd (Subsingleton.elim u v) (G.ne_of_adj hadj)
      rw [hall, Fintype.card_piFinset]
      simp only [Finset.card_range, Finset.prod_const, Finset.card_univ]
      change m ^ n = m
      rw [hn1, pow_one]
    rw [hconst, hnoedge L hL]
  by_cases hn2 : n = 2
  · have hpair : ∃ u v : V, u ≠ v ∧ Finset.univ = {u, v} := by
      have hcard : (Finset.univ : Finset V).card = 2 := by simpa [Finset.card_univ] using hn2
      rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, huniv⟩
      exact ⟨u, v, huv, huniv⟩
    rcases hpair with ⟨u, v, huv, huniv⟩
    by_cases hadj : G.Adj u v
    · have hsum_L : listColorCount G L + (badSet L {s(u, v)}).card = m * m := by
        have hpi : (Fintype.piFinset L).card = m * m := by
          rw [Fintype.card_piFinset]
          simp only [hL, Finset.prod_const, Finset.card_univ]
          change m ^ n = m * m
          rw [hn2, sq]
        rw [← hpi]
        unfold listColorCount listColorings badSet
        have hcompl :
            (Fintype.piFinset L).filter (fun f => ∀ a b, G.Adj a b → f a ≠ f b) =
              (Fintype.piFinset L).filter (fun f => ¬ (∀ ed ∈ ({s(u, v)} : Finset (Sym2 V)),
                edgeMono f ed = true)) := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, edgeMono_mk,
            decide_eq_true_eq]
          constructor
          · rintro ⟨hf, hprop⟩
            exact ⟨hf, hprop u v hadj⟩
          · rintro ⟨hf, hne⟩
            refine ⟨hf, fun a b hab => ?_⟩
            have ha : a = u ∨ a = v := by
              have : a ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ a
              simpa using this
            have hb : b = u ∨ b = v := by
              have : b ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ b
              simpa using this
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd hab (G.loopless.irrefl _)
            · exact hne
            · exact Ne.symm hne
            · exact absurd hab (G.loopless.irrefl _)
        rw [hcompl, add_comm]
        exact Finset.card_filter_add_card_filter_not _
      have hsum_C : chromPolyCount G m + (badSet (fun _ : V => Finset.range m) {s(u, v)}).card =
          m * m := by
        have hpi : (Fintype.piFinset (fun _ : V => Finset.range m)).card = m * m := by
          rw [Fintype.card_piFinset]
          simp only [Finset.card_range, Finset.prod_const, Finset.card_univ]
          change m ^ n = m * m
          rw [hn2, sq]
        rw [← hpi]
        unfold chromPolyCount listColorCount listColorings badSet
        have hcompl :
            (Fintype.piFinset (fun _ : V => Finset.range m)).filter
              (fun f => ∀ a b, G.Adj a b → f a ≠ f b) =
              (Fintype.piFinset (fun _ : V => Finset.range m)).filter
                (fun f => ¬ (∀ ed ∈ ({s(u, v)} : Finset (Sym2 V)), edgeMono f ed = true)) := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, edgeMono_mk,
            decide_eq_true_eq]
          constructor
          · rintro ⟨hf, hprop⟩
            exact ⟨hf, hprop u v hadj⟩
          · rintro ⟨hf, hne⟩
            refine ⟨hf, fun a b hab => ?_⟩
            have ha : a = u ∨ a = v := by
              have : a ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ a
              simpa using this
            have hb : b = u ∨ b = v := by
              have : b ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ b
              simpa using this
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd hab (G.loopless.irrefl _)
            · exact hne
            · exact Ne.symm hne
            · exact absurd hab (G.loopless.irrefl _)
        rw [hcompl, add_comm]
        exact Finset.card_filter_add_card_filter_not _
      have hbL := card_badSet_singleton L hL huv
      have hbC := card_badSet_singleton (fun _ : V => Finset.range m)
        (fun _ => Finset.card_range m) huv
      have hinter : (L u ∩ L v).card ≤ m := by
        calc
          (L u ∩ L v).card ≤ (L u).card := Finset.card_le_card Finset.inter_subset_left
          _ = m := hL u
      have hcard2 : Fintype.card V = 2 := hn2
      simp only [hcard2, Nat.sub_self, pow_zero, mul_one, Finset.inter_self, Finset.card_range]
        at hbL hbC
      omega
    · -- n = 2 and no edge
      have hno : ∀ a b, ¬ G.Adj a b := by
        intro a b hab
        have ha : a = u ∨ a = v := by
          have : a ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ a
          simpa using this
        have hb : b = u ∨ b = v := by
          have : b ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ b
          simpa using this
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _ hab
        · exact hadj hab
        · exact hadj (G.symm.symm _ _ hab)
        · exact G.loopless.irrefl _ hab
      have hL_eq : listColorCount G L = m ^ n := by
        unfold listColorCount listColorings
        rw [Finset.filter_eq_self.mpr (fun _ _ a b hab => absurd hab (hno a b)),
          Fintype.card_piFinset]
        simp [hL, n]
      have hC_eq : chromPolyCount G m = m ^ n := by
        unfold chromPolyCount listColorCount listColorings
        rw [Finset.filter_eq_self.mpr (fun _ _ a b hab => absurd hab (hno a b)),
          Fintype.card_piFinset]
        simp [n]
      omega
  -- Main case: n ≥ 3
  have hn3 : 3 ≤ n := by omega
  have hm1 : 1 ≤ m := by
    have : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  -- Inclusion-exclusion difference in ℤ
  let C_L : V → Finset ℕ := fun _ => Finset.range m
  have hCL : ∀ v, (C_L v).card = m := fun _ => Finset.card_range m
  let sL : ℕ := ∑ ed ∈ G.edgeFinset, (m - edgeInterCard L ed)
  let term : Finset (Sym2 V) → ℤ := fun F =>
    (-1 : ℤ) ^ F.card * (((badSet L F).card : ℤ) - ((badSet C_L F).card : ℤ))
  have hdiff : (listColorCount G L : ℤ) - (chromPolyCount G m : ℤ) =
      ∑ F ∈ G.edgeFinset.powerset, term F := by
    rw [listColorCount_eq_sum_powerset G L, chromPolyCount,
      listColorCount_eq_sum_powerset G C_L, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp only [term]
    ring
  -- Split G.edgeFinset.powerset into |F| = 0, |F| = 1, |F| ≥ 2
  let P0 := G.edgeFinset.powerset.filter (fun F => F.card = 0)
  let P1 := G.edgeFinset.powerset.filter (fun F => F.card = 1)
  let P2 := G.edgeFinset.powerset.filter (fun F => 2 ≤ F.card)
  have hsplit : ∑ F ∈ G.edgeFinset.powerset, term F =
      (∑ F ∈ P0, term F) + (∑ F ∈ P1, term F) + (∑ F ∈ P2, term F) := by
    have hdisj01 : Disjoint P0 P1 := by
      rw [Finset.disjoint_left]
      intro F h0 h1
      simp only [P0, P1, Finset.mem_filter] at h0 h1
      omega
    have hdisj012 : Disjoint (P0 ∪ P1) P2 := by
      rw [Finset.disjoint_left]
      intro F h01 h2
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter] at h01 h2
      omega
    have hunion : G.edgeFinset.powerset = (P0 ∪ P1) ∪ P2 := by
      ext F
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hF
        rcases lt_or_ge F.card 2 with hlt | hge
        · by_cases h0 : F.card = 0
          · exact Or.inl (Or.inl ⟨hF, h0⟩)
          · exact Or.inl (Or.inr ⟨hF, by omega⟩)
        · exact Or.inr ⟨hF, hge⟩
      · rintro ((⟨hF, _⟩ | ⟨hF, _⟩) | ⟨hF, _⟩) <;> exact hF
    rw [hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  -- (1) |F| = 0 contributes 0
  have hP0 : ∑ F ∈ P0, term F = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    simp only [P0, Finset.mem_filter, Finset.card_eq_zero] at hF
    rcases hF with ⟨_, rfl⟩
    simp only [term, badSet, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Fintype.card_piFinset, hL, hCL, sub_self, mul_zero]
  -- (2) |F| = 1 contributes sL * m^(n - 2)
  have hP1 : ∑ F ∈ P1, term F = (sL : ℤ) * ((m ^ (n - 2) : ℕ) : ℤ) := by
    have hbij : ∑ F ∈ P1, term F = ∑ ed ∈ G.edgeFinset, term {ed} := by
      symm
      refine Finset.sum_bij (fun ed _ => {ed}) ?_ ?_ ?_ ?_
      · intro ed hed
        simp [P1, Finset.mem_powerset, hed]
      · intro e₁ _ e₂ _ h
        exact Finset.singleton_injective h
      · intro F hF
        simp only [P1, Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_one] at hF
        rcases hF with ⟨hsub, ed, rfl⟩
        exact ⟨ed, hsub (Finset.mem_singleton_self ed), rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hterm1 : ∀ ed ∈ G.edgeFinset,
        term {ed} = ((m - edgeInterCard L ed : ℕ) : ℤ) * ((m ^ (n - 2) : ℕ) : ℤ) := by
      intro ed hed
      induction ed using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hed
        have huv : u ≠ v := G.ne_of_adj hadj
        have hbL := card_badSet_singleton L hL huv
        have hbC := card_badSet_singleton C_L hCL huv
        simp only [term, Finset.card_singleton, pow_one, neg_one_mul, neg_sub, hbL, hbC,
          C_L, Finset.inter_self, Finset.card_range, edgeInterCard_mk, n]
        have hle : (L u ∩ L v).card ≤ m := by
          calc
            (L u ∩ L v).card ≤ (L u).card := Finset.card_le_card Finset.inter_subset_left
            _ = m := hL u
        push_cast [hle]
        ring
    rw [Finset.sum_congr rfl hterm1, ← Finset.sum_mul]
    simp [sL]
  -- (3) For every F ∈ P2 (|F| ≥ 2), bound |badSet C_L F| - |badSet L F| ≤ 2 * m^(n - 3) * sL
  have hP2_term : ∀ F ∈ P2,
      - (2 * (m ^ (n - 3) : ℤ) * (sL : ℤ)) ≤ term F := by
    intro F hF
    simp only [P2, Finset.mem_filter, Finset.mem_powerset] at hF
    rcases hF with ⟨hFG, hF2⟩
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
    have hH_adj : ∀ u v : V, H.Adj u v ↔ s(u, v) ∈ F := by
      intro u v
      simp only [H, SimpleGraph.fromEdgeSet_adj, SetLike.mem_coe]
      constructor
      · exact And.left
      · intro hmem
        refine ⟨hmem, ?_⟩
        have hadjG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hFG hmem)
        exact G.ne_of_adj hadjG
    -- Connected components of H form a finite nonempty type
    letI : Fintype H.ConnectedComponent :=
      Fintype.ofSurjective H.connectedComponentMk Quot.exists_rep
    let cF : ℕ := Fintype.card H.ConnectedComponent
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hcF_pos : 1 ≤ cF := by
      obtain ⟨v₀⟩ := hV_ne
      exact Fintype.card_pos_iff.mpr ⟨H.connectedComponentMk v₀⟩
    have hbadL : (badSet L F).card = ∏ c : H.ConnectedComponent, (compColors H L c).card :=
      card_badSet_eq_prod_compColors F H hH_adj L
    have hbadC : (badSet C_L F).card = m ^ cF := by
      rw [card_badSet_eq_prod_compColors F H hH_adj C_L]
      have hall : ∀ c : H.ConnectedComponent, (compColors H C_L c).card = m := by
        intro c
        have hfilt : compColors H C_L c = Finset.range m := by
          ext x
          rw [mem_compColors]
          simp only [Finset.mem_range, C_L]
          exact ⟨And.left, fun h => ⟨h, fun _ _ => h⟩⟩
        rw [hfilt, Finset.card_range]
      simp [hall, cF]
    have hcomp_le : ∀ c : H.ConnectedComponent, (compColors H L c).card ≤ m := by
      intro c
      calc
        (compColors H L c).card ≤ (L (Quot.out c)).card :=
          Finset.card_le_card (compColors_subset H L c)
        _ = m := hL (Quot.out c)
    have hbad_le : (badSet L F).card ≤ (badSet C_L F).card := by
      rw [hbadL, hbadC]
      calc
        ∏ c : H.ConnectedComponent, (compColors H L c).card
            ≤ ∏ _c : H.ConnectedComponent, m :=
              Finset.prod_le_prod (fun c _ => hcomp_le c)
        _ = m ^ cF := by simp [cF]
    -- Substep 3i: Component cut bound
    let compEdges : H.ConnectedComponent → Finset (Sym2 V) := fun c =>
      F.filter (fun ed => ∀ v ∈ ed, H.connectedComponentMk v = c)
    have hcut_comp : ∀ c : H.ConnectedComponent,
        m - (compColors H L c).card ≤ 2 * ∑ ed ∈ compEdges c, (m - edgeInterCard L ed) := by
      intro c
      have hsub : L (Quot.out c) \ compColors H L c ⊆
          (compEdges c).biUnion (edgeSymmDiff L) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases hx with ⟨hxL, hxNot⟩
        rw [mem_compColors] at hxNot
        simp only [hxL, true_and, not_forall] at hxNot
        rcases hxNot with ⟨v, hv, hxv⟩
        have hreach : H.Reachable (Quot.out c) v :=
          SimpleGraph.ConnectedComponent.exact ((Quot.out_eq c).trans hv.symm)
        obtain ⟨p⟩ := hreach
        obtain ⟨a, b, hab, hca, hsd⟩ := exists_edge_symmDiff_of_walk L p hxL hxv
        rw [Finset.mem_biUnion]
        refine ⟨s(a, b), ?_, by simpa using hsd⟩
        rw [Finset.mem_filter]
        refine ⟨(hH_adj a b).mp hab, fun w hw => ?_⟩
        have hca_eq : H.connectedComponentMk a = c :=
          (SimpleGraph.ConnectedComponent.sound hca.symm).trans (Quot.out_eq c)
        have hcb_eq : H.connectedComponentMk b = c :=
          (SimpleGraph.ConnectedComponent.sound hab.symm.reachable).trans hca_eq
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hca_eq
        · exact hcb_eq
      have hcard_sdiff : (L (Quot.out c) \ compColors H L c).card = m - (compColors H L c).card := by
        rw [Finset.card_sdiff_of_subset (compColors_subset H L c), hL (Quot.out c)]
      calc
        m - (compColors H L c).card
            = (L (Quot.out c) \ compColors H L c).card := hcard_sdiff.symm
        _ ≤ ((compEdges c).biUnion (edgeSymmDiff L)).card := Finset.card_le_card hsub
        _ ≤ ∑ ed ∈ compEdges c, (edgeSymmDiff L ed).card := Finset.card_biUnion_le
        _ = ∑ ed ∈ compEdges c, 2 * (m - edgeInterCard L ed) :=
            Finset.sum_congr rfl fun ed _ => card_edgeSymmDiff L hL ed
        _ = 2 * ∑ ed ∈ compEdges c, (m - edgeInterCard L ed) := (Finset.mul_sum _ _ _).symm
    have hsum_cut : ∑ c : H.ConnectedComponent, (m - (compColors H L c).card) ≤ 2 * sL := by
      have hdisj : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint
          compEdges := by
        intro c₁ _ c₂ _ hne
        change Disjoint (compEdges c₁) (compEdges c₂)
        rw [Finset.disjoint_left]
        intro ed h1 h2
        simp only [compEdges, Finset.mem_filter] at h1 h2
        induction ed using Sym2.ind with
        | _ u v =>
          exact hne ((h1.2 u (Sym2.mem_mk_left u v)).symm.trans (h2.2 u (Sym2.mem_mk_left u v)))
      have hbi_sub : (Finset.univ : Finset H.ConnectedComponent).biUnion compEdges ⊆ G.edgeFinset := by
        intro ed hed
        rw [Finset.mem_biUnion] at hed
        rcases hed with ⟨c, _, hc⟩
        exact hFG (Finset.mem_filter.mp hc).1
      calc
        ∑ c : H.ConnectedComponent, (m - (compColors H L c).card)
            ≤ ∑ c : H.ConnectedComponent, 2 * ∑ ed ∈ compEdges c, (m - edgeInterCard L ed) :=
              Finset.sum_le_sum fun c _ => hcut_comp c
        _ = 2 * ∑ c : H.ConnectedComponent, ∑ ed ∈ compEdges c, (m - edgeInterCard L ed) :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * ∑ ed ∈ (Finset.univ : Finset H.ConnectedComponent).biUnion compEdges,
              (m - edgeInterCard L ed) := by
            rw [Finset.sum_biUnion hdisj]
        _ ≤ 2 * sL := by
            apply Nat.mul_le_mul_left 2
            exact Finset.sum_le_sum_of_subset hbi_sub
    -- Substep 3ii: Product telescoping
    have htele :
        (badSet C_L F).card - (badSet L F).card ≤ m ^ (cF - 1) * (2 * sL) := by
      rw [hbadC, hbadL]
      have hne_c : (Finset.univ : Finset H.ConnectedComponent).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      have h1 := pow_sub_prod_le (Finset.univ : Finset H.ConnectedComponent)
        (fun c => (compColors H L c).card) m hne_c (fun c _ => hcomp_le c)
      simp only [Finset.card_univ] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ hsum_cut)
    -- Substep 3iii: Component count cF ≤ n - 2
    have hcF_le : cF ≤ n - 2 :=
      card_connectedComponent_le_sub_two F H hH_adj hF2
    -- Combine into term F ≥ -(2 * m^(n-3) * sL)
    have hpow_le : m ^ (cF - 1) ≤ m ^ (n - 3) :=
      Nat.pow_le_pow_right hm1 (by omega)
    have hdiff_nat : (badSet C_L F).card - (badSet L F).card ≤ 2 * m ^ (n - 3) * sL := by
      calc
        (badSet C_L F).card - (badSet L F).card
            ≤ m ^ (cF - 1) * (2 * sL) := htele
        _ ≤ m ^ (n - 3) * (2 * sL) := Nat.mul_le_mul_right _ hpow_le
        _ = 2 * m ^ (n - 3) * sL := by ring
    have hdiff_int : ((badSet C_L F).card : ℤ) - ((badSet L F).card : ℤ) ≤
        2 * (m ^ (n - 3) : ℤ) * (sL : ℤ) := by
      have : (((badSet C_L F).card - (badSet L F).card : ℕ) : ℤ) ≤
          ((2 * m ^ (n - 3) * sL : ℕ) : ℤ) := by exact_mod_cast hdiff_nat
      rw [Nat.cast_sub hbad_le] at this
      push_cast at this
      exact this
    have hnonneg : (0 : ℤ) ≤ ((badSet C_L F).card : ℤ) - ((badSet L F).card : ℤ) := by
      have : ((badSet L F).card : ℤ) ≤ ((badSet C_L F).card : ℤ) := by exact_mod_cast hbad_le
      omega
    have hneg1 : (-1 : ℤ) ^ F.card = 1 ∨ (-1 : ℤ) ^ F.card = -1 := by
      clear * -
      induction F.card with
      | zero => left; rfl
      | succ k ih =>
        rcases ih with h | h
        · right; rw [pow_succ, h]; omega
        · left; rw [pow_succ, h]; omega
    rcases hneg1 with hpos | hneg
    · simp only [term, hpos, one_mul]
      linarith
    · simp only [term, hneg, neg_one_mul, neg_sub]
      linarith
  -- Sum over P2 (|P2| ≤ 2^e)
  have hP2_card : P2.card ≤ 2 ^ e := by
    calc
      P2.card ≤ G.edgeFinset.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ e := Finset.card_powerset G.edgeFinset
  have hP2 : -((2 ^ e : ℕ) : ℤ) * (2 * (m ^ (n - 3) : ℤ) * (sL : ℤ)) ≤ ∑ F ∈ P2, term F := by
    calc
      -((2 ^ e : ℕ) : ℤ) * (2 * (m ^ (n - 3) : ℤ) * (sL : ℤ))
          ≤ -(P2.card : ℤ) * (2 * (m ^ (n - 3) : ℤ) * (sL : ℤ)) := by
            have h1 : (P2.card : ℤ) ≤ ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hP2_card
            have h2 : (0 : ℤ) ≤ 2 * (m ^ (n - 3) : ℤ) * (sL : ℤ) :=
              mul_nonneg (mul_nonneg (by omega) (pow_nonneg (Nat.cast_nonneg m) _)) (Nat.cast_nonneg sL)
            nlinarith
      _ = ∑ _F ∈ P2, -(2 * (m ^ (n - 3) : ℤ) * (sL : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ ∑ F ∈ P2, term F := Finset.sum_le_sum hP2_term
  -- Final assembly in ℤ
  have hpow_step : (m ^ (n - 2) : ℤ) = (m : ℤ) * (m ^ (n - 3) : ℤ) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, pow_succ']
  have hm_int : ((2 ^ (e + 1) : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfinal : (0 : ℤ) ≤ (listColorCount G L : ℤ) - (chromPolyCount G m : ℤ) := by
    rw [hdiff, hsplit, hP0, zero_add, hP1]
    have hpow_nn : (0 : ℤ) ≤ (m ^ (n - 3) : ℤ) := pow_nonneg (Nat.cast_nonneg m) _
    have hsL_nn : (0 : ℤ) ≤ (sL : ℤ) := Nat.cast_nonneg sL
    have h2e : ((2 ^ (e + 1) : ℕ) : ℤ) = 2 * ((2 ^ e : ℕ) : ℤ) := by
      rw [pow_succ']
      push_cast
      ring
    have hcast_pow : ((m ^ (n - 2) : ℕ) : ℤ) = (m : ℤ) * (m ^ (n - 3) : ℤ) := by
      push_cast
      exact hpow_step
    rw [hcast_pow]
    have hprod_nn : (0 : ℤ) ≤ (sL : ℤ) * (m ^ (n - 3) : ℤ) := mul_nonneg hsL_nn hpow_nn
    have hmul_le : ((2 ^ (e + 1) : ℕ) : ℤ) * ((sL : ℤ) * (m ^ (n - 3) : ℤ)) ≤
        (m : ℤ) * ((sL : ℤ) * (m ^ (n - 3) : ℤ)) :=
      mul_le_mul_of_nonneg_right hm_int hprod_nn
    rw [h2e] at hmul_le
    linarith
  omega

end OpenMathProof.AllredMudrock
