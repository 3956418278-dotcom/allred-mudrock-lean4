import OpenMathProof.AllredMudrock.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Module C: The `K_p` Switching Lemma

For a `(p + m)`-assignment `L` on `K_p` (`Fin p`) and a finite color set `W` of size
`p + m - d` (`1 ≤ d ≤ p`), let `N_k` be the set of proper `L`-colorings `φ` of `K_p`
with `|φ(Fin p) \ W| = k`. By 1-step bipartite switching double-counting, we prove:
1. `(p - k) * (d - k) * |N_k| ≤ (k + 1) * (m + k + 1 - d) * |N_{k+1}|` for `0 ≤ k < d`.
2. `(p - D) * |{φ ∈ Col(K_p, L) : |φ(Fin p) \ W| < d}| ≤ 2 * D * m * P(K_p, L)`
   whenever `1 ≤ d ≤ D` and `D + 2 * D * m ≤ p`.
-/

namespace OpenMathProof.AllredMudrock

open scoped BigOperators

/-- The `k`-th layer `N_k`: proper `L`-colorings of `K_p` using exactly `k` colors outside `W`. -/
def kpLayer (p : ℕ) {α : Type*} [DecidableEq α] (L : Fin p → Finset α) (W : Finset α) (k : ℕ) :
    Finset (Fin p → α) :=
  (listColorings (⊤ : SimpleGraph (Fin p)) L).filter (fun φ => (Finset.univ.image φ \ W).card = k)

/-- One-step switching relation between `φ ∈ N_k` and `φ' ∈ N_{k+1}`:
they differ at a unique vertex `u` where `φ u ∈ W` and `φ' u ∉ W`. -/
def switchRel {p : ℕ} {α : Type*} [DecidableEq α] (W : Finset α) (φ φ' : Fin p → α) : Prop :=
  ∃ u : Fin p, φ u ∈ W ∧ φ' u ∉ W ∧ ∀ w : Fin p, w ≠ u → φ' w = φ w

instance switchRelDecidable {p : ℕ} {α : Type*} [DecidableEq α] (W : Finset α) :
    DecidableRel (switchRel (p := p) W) := fun φ φ' => by
  unfold switchRel
  infer_instance

private lemma card_filter_mem_eq_card_inter {p : ℕ} {α : Type*} [DecidableEq α]
    {L : Fin p → Finset α} {W : Finset α} {φ : Fin p → α}
    (hφ : φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) L) :
    (Finset.univ.filter (fun u : Fin p => φ u ∈ W)).card = (Finset.univ.image φ ∩ W).card := by
  refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem φ (Finset.mem_univ u), hu.2⟩
  · intro u₁ _ u₂ _ heq
    exact clique_coloring_injective hφ heq
  · intro c hc
    rw [Finset.mem_inter, Finset.mem_image] at hc
    rcases hc with ⟨⟨u, _, rfl⟩, hcW⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcW⟩, rfl⟩

private lemma card_filter_notMem_eq_card_sdiff {p : ℕ} {α : Type*} [DecidableEq α]
    {L : Fin p → Finset α} {W : Finset α} {φ : Fin p → α}
    (hφ : φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) L) :
    (Finset.univ.filter (fun u : Fin p => φ u ∉ W)).card = (Finset.univ.image φ \ W).card := by
  refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem φ (Finset.mem_univ u), hu.2⟩
  · intro u₁ _ u₂ _ heq
    exact clique_coloring_injective hφ heq
  · intro c hc
    rw [Finset.mem_sdiff, Finset.mem_image] at hc
    rcases hc with ⟨⟨u, _, rfl⟩, hcW⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcW⟩, rfl⟩

/-- **Lemma C(1) (One-Step Switching Inequality):**
For `0 ≤ k < d ≤ p` and `|W| = p + m - d`,
`(p - k) * (d - k) * |N_k| ≤ (k + 1) * (m + k + 1 - d) * |N_{k+1}|`. -/
theorem kp_switching_step {p m d k : ℕ} {α : Type*} [DecidableEq α]
    (L : Fin p → Finset α) (W : Finset α)
    (hL : ∀ u, (L u).card = p + m)
    (hW : W.card = p + m - d)
    (hd_le : d ≤ p) (hk : k < d) :
    (p - k) * (d - k) * (kpLayer p L W k).card ≤
      (k + 1) * (m + k + 1 - d) * (kpLayer p L W (k + 1)).card := by
  by_cases hmk : m + k < d
  · -- Then kpLayer p L W k = ∅
    have hempty : kpLayer p L W k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro φ hφ
      rw [kpLayer, Finset.mem_filter] at hφ
      have hcard := clique_coloring_card_image hφ.1
      have hsum := Finset.card_sdiff_add_card_inter (Finset.univ.image φ) W
      have hinter_le : (Finset.univ.image φ ∩ W).card ≤ W.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _
  · push Not at hmk
    -- Double-counting via Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    have hout : ∀ φ ∈ kpLayer p L W k,
        (p - k) * (d - k) ≤ (Finset.bipartiteAbove (switchRel W) (kpLayer p L W (k + 1)) φ).card := by
      intro φ hφ
      rw [kpLayer, Finset.mem_filter] at hφ
      rcases hφ with ⟨hφ_col, hφ_k⟩
      let UW : Finset (Fin p) := Finset.univ.filter (fun u => φ u ∈ W)
      let C : Fin p → Finset α := fun u => (L u \ W) \ Finset.univ.image φ
      have hUW_card : UW.card = p - k := by
        rw [card_filter_mem_eq_card_inter hφ_col]
        have hsum := Finset.card_sdiff_add_card_inter (Finset.univ.image φ) W
        have hcard := clique_coloring_card_image hφ_col
        omega
      have hC_ge : ∀ u ∈ UW, d - k ≤ (C u).card := by
        intro u _
        have hEq : C u = (L u \ W) \ (Finset.univ.image φ \ W) := by
          ext c
          simp only [C, Finset.mem_sdiff]
          tauto
        rw [hEq]
        have h1 : (L u \ W).card - (Finset.univ.image φ \ W).card ≤
            ((L u \ W) \ (Finset.univ.image φ \ W)).card := Finset.le_card_sdiff _ _
        have h2 : (L u).card - W.card ≤ (L u \ W).card := Finset.le_card_sdiff _ _
        rw [hφ_k] at h1
        rw [hL u, hW] at h2
        omega
      have hsig_ge : (p - k) * (d - k) ≤ (UW.sigma C).card := by
        rw [Finset.card_sigma]
        calc
          (p - k) * (d - k) = ∑ _u ∈ UW, (d - k) := by rw [Finset.sum_const, smul_eq_mul, hUW_card]
          _ ≤ ∑ u ∈ UW, (C u).card := Finset.sum_le_sum hC_ge
      refine le_trans hsig_ge ?_
      refine Finset.card_le_card_of_injOn (fun x => Function.update φ x.1 x.2) ?_ ?_
      · intro ⟨u, c⟩ hx
        simp only [Finset.mem_coe, Finset.mem_sigma, UW, C, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff] at hx ⊢
        rcases hx with ⟨huW, ⟨hcL, hcNotW⟩, hcNotImg⟩
        rw [Finset.mem_bipartiteAbove, kpLayer, Finset.mem_filter]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_listColorings]
          refine ⟨fun w => ?_, fun w₁ w₂ hne => ?_⟩
          · by_cases hw : w = u
            · subst hw; simpa using hcL
            · simpa [Function.update_of_ne hw] using (mem_listColorings.mp hφ_col).1 w
          · by_cases hw1 : w₁ = u
            · subst hw1
              have hw2 : w₂ ≠ w₁ := hne.symm
              simp only [Function.update_self, Function.update_of_ne hw2]
              intro heq
              exact hcNotImg (Finset.mem_image.mpr ⟨w₂, Finset.mem_univ w₂, heq.symm⟩)
            · by_cases hw2 : w₂ = u
              · subst hw2
                simp only [Function.update_of_ne hw1, Function.update_self]
                intro heq
                exact hcNotImg (Finset.mem_image.mpr ⟨w₁, Finset.mem_univ w₁, heq⟩)
              · simp only [Function.update_of_ne hw1, Function.update_of_ne hw2]
                exact (mem_listColorings.mp hφ_col).2 w₁ w₂ hne
        · have himg_eq :
              Finset.univ.image (Function.update φ u c) \ W =
                insert c (Finset.univ.image φ \ W) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert]
            constructor
            · rintro ⟨⟨w, rfl⟩, hxW⟩
              by_cases hw : w = u
              · subst hw; left; simp
              · right
                rw [Function.update_of_ne hw] at hxW ⊢
                exact ⟨⟨w, rfl⟩, hxW⟩
            · rintro (rfl | ⟨⟨w, rfl⟩, hxW⟩)
              · exact ⟨⟨u, by simp⟩, hcNotW⟩
              · have hw : w ≠ u := by
                  rintro rfl
                  exact hxW huW
                exact ⟨⟨w, Function.update_of_ne hw c φ⟩, hxW⟩
          rw [himg_eq, Finset.card_insert_of_notMem, hφ_k]
          intro hmem
          exact hcNotImg (Finset.mem_sdiff.mp hmem).1
        · exact ⟨u, huW, by simpa using hcNotW, fun w hw => Function.update_of_ne hw c φ⟩
      · intro ⟨u₁, c₁⟩ hx₁ ⟨u₂, c₂⟩ hx₂ heq
        simp only [Finset.mem_coe, Finset.mem_sigma, UW, C, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff] at hx₁ hx₂
        have hu : u₁ = u₂ := by
          by_contra hne
          have hval := congrFun heq u₁
          dsimp only at hval
          rw [Function.update_self, Function.update_of_ne hne] at hval
          exact hx₁.2.1.2 (hval ▸ hx₁.1)
        subst hu
        have hc : c₁ = c₂ := by
          have hval := congrFun heq u₁
          simpa using hval
        subst hc
        rfl
    have hin : ∀ φ' ∈ kpLayer p L W (k + 1),
        (Finset.bipartiteBelow (switchRel W) (kpLayer p L W k) φ').card ≤
          (k + 1) * (m + k + 1 - d) := by
      intro φ' hφ'
      rw [kpLayer, Finset.mem_filter] at hφ'
      rcases hφ' with ⟨hφ'_col, hφ'_k⟩
      let Uout : Finset (Fin p) := Finset.univ.filter (fun u => φ' u ∉ W)
      let Wavail : Finset α := W \ Finset.univ.image φ'
      have hUout_card : Uout.card = k + 1 := by
        rw [card_filter_notMem_eq_card_sdiff hφ'_col, hφ'_k]
      have hWavail_card : Wavail.card = m + k + 1 - d := by
        have hsum1 := Finset.card_sdiff_add_card_inter W (Finset.univ.image φ')
        have hsum2 := Finset.card_sdiff_add_card_inter (Finset.univ.image φ') W
        have hcomm : W ∩ Finset.univ.image φ' = Finset.univ.image φ' ∩ W := Finset.inter_comm _ _
        have hcard := clique_coloring_card_image hφ'_col
        rw [hcomm, hW] at hsum1
        rw [hφ'_k, hcard] at hsum2
        dsimp only [Wavail]
        omega
      have hprod_card : (Uout ×ˢ Wavail).card = (k + 1) * (m + k + 1 - d) := by
        rw [Finset.card_product, hUout_card, hWavail_card]
      rw [← hprod_card]
      -- Extract the unique switching vertex u for each φ ∈ bipartiteBelow
      have hex_u : ∀ φ, φ ∈ Finset.bipartiteBelow (switchRel W) (kpLayer p L W k) φ' →
          ∃ u : Fin p, φ u ∈ W ∧ φ' u ∉ W ∧ ∀ w : Fin p, w ≠ u → φ' w = φ w :=
        fun φ hφ => (Finset.mem_filter.mp hφ).2
      refine Finset.card_le_card_of_injOn
        (fun φ => if h : φ ∈ Finset.bipartiteBelow (switchRel W) (kpLayer p L W k) φ'
          then ((hex_u φ h).choose, φ (hex_u φ h).choose)
          else (⟨0, by omega⟩, φ ⟨0, by omega⟩))
        ?_ ?_
      · intro φ hφ
        rw [Finset.mem_coe] at hφ ⊢
        simp only [hφ, ↓reduceDIte]
        set u := (hex_u φ hφ).choose
        have hu := (hex_u φ hφ).choose_spec
        have hφ_col : φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) L :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).1
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨⟨Finset.mem_univ u, hu.2.1⟩, hu.1, ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
        have hwu : w ≠ u := by
          rintro rfl
          exact hu.2.1 (hw ▸ hu.1)
        have hEq : φ w = φ u := (hu.2.2 w hwu).symm.trans hw
        exact hwu (clique_coloring_injective hφ_col hEq)
      · intro φ₁ hφ₁ φ₂ hφ₂ heq
        rw [Finset.mem_coe] at hφ₁ hφ₂
        simp only [hφ₁, hφ₂, ↓reduceDIte] at heq
        rcases Prod.mk.inj heq with ⟨hu_eq, hc_eq⟩
        set u₁ := (hex_u φ₁ hφ₁).choose
        set u₂ := (hex_u φ₂ hφ₂).choose
        have h1 := (hex_u φ₁ hφ₁).choose_spec
        have h2 := (hex_u φ₂ hφ₂).choose_spec
        funext w
        by_cases hw : w = u₁
        · subst hw
          simpa [hu_eq] using hc_eq
        · have hw2 : w ≠ u₂ := hu_eq ▸ hw
          exact (h1.2.2 w hw).symm.trans (h2.2.2 w hw2)
    have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (switchRel W)
      (s := kpLayer p L W k) (t := kpLayer p L W (k + 1))
    have hL_bound :
        (p - k) * (d - k) * (kpLayer p L W k).card ≤
          ∑ φ ∈ kpLayer p L W k,
            (Finset.bipartiteAbove (switchRel W) (kpLayer p L W (k + 1)) φ).card := by
      calc
        (p - k) * (d - k) * (kpLayer p L W k).card
            = ∑ _φ ∈ kpLayer p L W k, (p - k) * (d - k) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ φ ∈ kpLayer p L W k,
              (Finset.bipartiteAbove (switchRel W) (kpLayer p L W (k + 1)) φ).card :=
            Finset.sum_le_sum hout
    have hR_bound :
        ∑ φ' ∈ kpLayer p L W (k + 1),
          (Finset.bipartiteBelow (switchRel W) (kpLayer p L W k) φ').card ≤
          (k + 1) * (m + k + 1 - d) * (kpLayer p L W (k + 1)).card := by
      calc
        ∑ φ' ∈ kpLayer p L W (k + 1),
            (Finset.bipartiteBelow (switchRel W) (kpLayer p L W k) φ').card
            ≤ ∑ _φ' ∈ kpLayer p L W (k + 1), (k + 1) * (m + k + 1 - d) := Finset.sum_le_sum hin
        _ = (k + 1) * (m + k + 1 - d) * (kpLayer p L W (k + 1)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- **Lemma C(2) (Inductive Sum Bound):**
Whenever `1 ≤ d ≤ D` and `D + 2 * D * m ≤ p`,
`(p - D) * |{φ ∈ Col(K_p, L) : |φ(Fin p) \ W| < d}| ≤ 2 * D * m * P(K_p, L)`. -/
theorem kp_switching_bound {p m d D : ℕ} {α : Type*} [DecidableEq α]
    (L : Fin p → Finset α) (W : Finset α)
    (hL : ∀ u, (L u).card = p + m)
    (hW : W.card = p + m - d)
    (hd1 : 1 ≤ d) (hdD : d ≤ D) (hp : D + 2 * D * m ≤ p) :
    (p - D) * ((listColorings (⊤ : SimpleGraph (Fin p)) L).filter
        (fun φ => (Finset.univ.image φ \ W).card < d)).card ≤
      2 * D * m * listColorCount (⊤ : SimpleGraph (Fin p)) L := by
  have hd_le_p : d ≤ p := by omega
  -- Step inequality: (p - D) * |N_k| ≤ D * m * |N_{k+1}| for all k < d
  have hstep : ∀ k, k < d →
      (p - D) * (kpLayer p L W k).card ≤ D * m * (kpLayer p L W (k + 1)).card := by
    intro k hk
    have h1 := kp_switching_step L W hL hW hd_le_p hk
    have hL1 : p - D ≤ (p - k) * (d - k) := by
      have hp_le : p - D ≤ p - k := by omega
      have hdk : 1 ≤ d - k := by omega
      calc
        p - D ≤ p - k := hp_le
        _ = (p - k) * 1 := (mul_one _).symm
        _ ≤ (p - k) * (d - k) := Nat.mul_le_mul_left _ hdk
    have hR1 : (k + 1) * (m + k + 1 - d) ≤ D * m := by
      apply Nat.mul_le_mul <;> omega
    calc
      (p - D) * (kpLayer p L W k).card
          ≤ (p - k) * (d - k) * (kpLayer p L W k).card := Nat.mul_le_mul_right _ hL1
      _ ≤ (k + 1) * (m + k + 1 - d) * (kpLayer p L W (k + 1)).card := h1
      _ ≤ D * m * (kpLayer p L W (k + 1)).card := Nat.mul_le_mul_right _ hR1
  -- Inductive bound: (p - D) * ∑_{k=0}^{r} |N_k| ≤ 2 * D * m * |N_{r+1}| for all r < d
  have hind : ∀ r, r < d →
      (p - D) * (∑ k ∈ Finset.range (r + 1), (kpLayer p L W k).card) ≤
        2 * D * m * (kpLayer p L W (r + 1)).card := by
    intro r
    induction r with
    | zero =>
      intro h0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have hs := hstep 0 h0
      have h2 : D * m * (kpLayer p L W 1).card ≤ 2 * D * m * (kpLayer p L W 1).card := by
        have : D * m ≤ 2 * D * m := by nlinarith
        exact Nat.mul_le_mul_right _ this
      exact le_trans hs h2
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, mul_add]
      have hprev := ih (by omega)
      have hnext := hstep (r + 1) hr
      have h2Dm : 2 * D * m ≤ p - D := by omega
      have h1 : 2 * D * m * (kpLayer p L W (r + 1)).card + (p - D) * (kpLayer p L W (r + 1)).card ≤
          2 * ((p - D) * (kpLayer p L W (r + 1)).card) := by
        have := Nat.mul_le_mul_right (kpLayer p L W (r + 1)).card h2Dm
        omega
      have h2 : 2 * ((p - D) * (kpLayer p L W (r + 1)).card) ≤
          2 * (D * m * (kpLayer p L W (r + 1 + 1)).card) := Nat.mul_le_mul_left 2 hnext
      have h3 : 2 * (D * m * (kpLayer p L W (r + 1 + 1)).card) =
          2 * D * m * (kpLayer p L W (r + 1 + 1)).card := by
        simp only [mul_assoc]
      omega
  -- Relate the filtered set cardinality to ∑_{k < d} |N_k|
  have hsum_eq :
      ((listColorings (⊤ : SimpleGraph (Fin p)) L).filter
          (fun φ => (Finset.univ.image φ \ W).card < d)).card =
        ∑ k ∈ Finset.range d, (kpLayer p L W k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext φ
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, kpLayer]
      constructor
      · rintro ⟨hφ, hlt⟩
        exact ⟨(Finset.univ.image φ \ W).card, hlt, hφ, rfl⟩
      · rintro ⟨k, hk, hφ, heq⟩
        exact ⟨hφ, heq ▸ hk⟩
    · intro i _ j _ hij
      change Disjoint (kpLayer p L W i) (kpLayer p L W j)
      rw [Finset.disjoint_left]
      intro φ hi hj
      simp only [kpLayer, Finset.mem_filter] at hi hj
      exact hij (hi.2.symm.trans hj.2)
  rw [hsum_eq]
  have hd_eq : (d - 1) + 1 = d := by omega
  have hbound := hind (d - 1) (by omega)
  rw [hd_eq] at hbound
  have hNd_le : (kpLayer p L W d).card ≤ listColorCount (⊤ : SimpleGraph (Fin p)) L := by
    unfold kpLayer listColorCount
    exact Finset.card_filter_le _ _
  exact le_trans hbound (Nat.mul_le_mul_left _ hNd_le)

end OpenMathProof.AllredMudrock
