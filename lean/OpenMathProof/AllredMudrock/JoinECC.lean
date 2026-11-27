import OpenMathProof.AllredMudrock.Defs
import OpenMathProof.AllredMudrock.Donner
import OpenMathProof.AllredMudrock.Switching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Module D & Assembly: Proof of the Allred–Mudrock Conjecture (`conj:join`)

We prove:
1. **Theorem D (`fixed_m_join_ecc`):** For any finite simple graph `G` on `n ≥ 1` vertices,
   any `m ≥ 1`, and any `p ≥ D(n, m) + 2 ^ (n + 1) * D(n, m) * m * (m + 1)` (where
   `D(n, m) = n ^ 2 + 2 * m * n + m`), every `(p + m)`-assignment `L` of `K_p ∨ G` satisfies
   `chromPolyCount (joinComplete p G) (p + m) ≤ listColorCount (joinComplete p G) L`.
2. **Explicit Quantitative Theorem (`allred_mudrock_join_explicit`):** For every finite
   simple graph `G`, every `p ≥ allredMudrockThreshold (Fintype.card V) G.edgeFinset.card`,
   every `M : ℕ`, and every `M`-assignment `L` of `K_p ∨ G`,
   `chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L`.
3. **Flagship Theorem (`allred_mudrock_join_conjecture`):** Complete resolution of
   Conjecture `conj:join` of Allred & Mudrock (`arXiv:2505.05662`).
4. **Exact Minimum Attainment (`allred_mudrock_join_eq_inf`):** `P_ℓ(K_p ∨ G, M) = P(K_p ∨ G, M)`
   for all `M : ℕ`.
-/

namespace OpenMathProof.AllredMudrock

open scoped BigOperators

/-! ### Explicit Threshold Functions -/

/-- `D(n, m) = n * (n + 2 * m) + m = n^2 + 2 * m * n + m`. -/
def allredD (n m : ℕ) : ℕ :=
  n * (n + 2 * m) + m

/-- Threshold `p₀(n, m) = D(n, m) + 2^(n + 1) * D(n, m) * m * (m + 1)` for Theorem D. -/
def fixedMThreshold (n m : ℕ) : ℕ :=
  let D := allredD n m
  D + 2 ^ (n + 1) * D * m * (m + 1)

/-- Explicit uniform threshold `p₀(n, e)` for the Allred–Mudrock join theorem. -/
def allredMudrockThreshold (n e : ℕ) : ℕ :=
  if n = 0 then 1 else fixedMThreshold n (2 ^ (e + 1))

private lemma allredD_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    allredD n m₁ ≤ allredD n m₂ := by
  unfold allredD
  have h1 : n + 2 * m₁ ≤ n + 2 * m₂ := by omega
  have h2 : n * (n + 2 * m₁) ≤ n * (n + 2 * m₂) := Nat.mul_le_mul_left n h1
  omega

private lemma fixedMThreshold_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    fixedMThreshold n m₁ ≤ fixedMThreshold n m₂ := by
  unfold fixedMThreshold
  have hD : allredD n m₁ ≤ allredD n m₂ := allredD_mono hm
  have h1 : 2 ^ (n + 1) * allredD n m₁ ≤ 2 ^ (n + 1) * allredD n m₂ :=
    Nat.mul_le_mul_left _ hD
  have h2 : 2 ^ (n + 1) * allredD n m₁ * m₁ ≤ 2 ^ (n + 1) * allredD n m₂ * m₂ :=
    Nat.mul_le_mul h1 hm
  have h3 : 2 ^ (n + 1) * allredD n m₁ * m₁ * (m₁ + 1) ≤
      2 ^ (n + 1) * allredD n m₂ * m₂ * (m₂ + 1) :=
    Nat.mul_le_mul h2 (by omega)
  exact Nat.add_le_add hD h3

/-! ### Greedy Extension Lemma -/

/-- Extending proper `L`-colorings of `G[Fᶜ]` across a set `F` of vertices whose lists have
size at least `|V| - 1 + k`: every coloring of `G[Fᶜ]` extends in at least `k ^ |F|` ways. -/
private theorem greedy_extend_induce {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (k : ℕ) :
    ∀ F : Finset V,
      (∀ v ∈ F, Fintype.card V - 1 + k ≤ (L v).card) →
      listColorCount (G.induce ((Fᶜ : Finset V) : Set V)) (fun a => L a.1) * k ^ F.card ≤
        listColorCount G L := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, pow_zero, mul_one]
    unfold listColorCount
    refine Finset.card_le_card_of_injOn (fun g v => g ⟨v, by simp⟩) ?_ ?_
    · intro g hg
      rw [Finset.mem_coe, mem_listColorings] at hg ⊢
      exact ⟨fun v => hg.1 ⟨v, by simp⟩, fun u v huv => hg.2 ⟨u, by simp⟩ ⟨v, by simp⟩ huv⟩
    · intro g₁ _ g₂ _ heq
      funext a
      exact congrFun heq a.1
  | @insert v F hv ih =>
    intro hF
    let A₁ : Finset V := (insert v F)ᶜ
    let A₂ : Finset V := Fᶜ
    have hv_notA1 : v ∉ A₁ := by simp [A₁]
    have hA1_sub : A₁ ⊆ A₂ := Finset.compl_subset_compl.mpr (Finset.subset_insert v F)
    have hA1_card : A₁.card ≤ Fintype.card V - 1 := by
      have hsub : A₁ ⊆ Finset.univ.erase v := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hv_notA1 (h ▸ hx), Finset.mem_univ x⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hle
      exact hle
    -- One-vertex extension: listColorCount G[A₁] * k ≤ listColorCount G[A₂]
    have hone :
        listColorCount (G.induce (A₁ : Set V)) (fun a => L a.1) * k ≤
          listColorCount (G.induce (A₂ : Set V)) (fun a => L a.1) := by
      unfold listColorCount
      let avail : ({a // a ∈ (A₁ : Set V)} → α) → Finset α := fun g =>
        L v \ Finset.univ.image g
      have havail_ge : ∀ g : {a // a ∈ (A₁ : Set V)} → α, k ≤ (avail g).card := by
        intro g
        have h1 : (L v).card - (Finset.univ.image g).card ≤ (avail g).card :=
          Finset.le_card_sdiff _ _
        have h2 : (Finset.univ.image g).card ≤ A₁.card := by
          calc
            (Finset.univ.image g).card ≤ (Finset.univ : Finset {a // a ∈ (A₁ : Set V)}).card :=
              Finset.card_image_le
            _ = A₁.card := by simp
        have hLv := hF v (Finset.mem_insert_self v F)
        omega
      have hsig :
          (listColorings (G.induce (A₁ : Set V)) (fun a => L a.1)).card * k ≤
            ((listColorings (G.induce (A₁ : Set V)) (fun a => L a.1)).sigma avail).card := by
        rw [Finset.card_sigma]
        calc
          (listColorings (G.induce (A₁ : Set V)) (fun a => L a.1)).card * k
              = ∑ _g ∈ listColorings (G.induce (A₁ : Set V)) (fun a => L a.1), k := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ g ∈ listColorings (G.induce (A₁ : Set V)) (fun a => L a.1), (avail g).card :=
              Finset.sum_le_sum fun g _ => havail_ge g
      refine le_trans hsig ?_
      refine Finset.card_le_card_of_injOn
        (fun x => fun (a : {w // w ∈ (A₂ : Set V)}) =>
          if h : a.1 ∈ A₁ then x.1 ⟨a.1, h⟩ else x.2) ?_ ?_
      · intro ⟨g, c⟩ hx
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_listColorings, avail,
          Finset.mem_sdiff] at hx ⊢
        rcases hx with ⟨hg, hcL, hcNotImg⟩
        have hnotA1_eq_v : ∀ a : {w // w ∈ (A₂ : Set V)}, a.1 ∉ A₁ → a.1 = v := by
          intro a ha
          have haF : a.1 ∉ F := Finset.mem_compl.mp a.2
          have haIns : a.1 ∈ insert v F := by
            by_contra h
            exact ha (Finset.mem_compl.mpr h)
          rcases Finset.mem_insert.mp haIns with heq | hmem
          · exact heq
          · exact absurd hmem haF
        refine ⟨fun a => ?_, fun a b hab => ?_⟩
        · by_cases ha : a.1 ∈ A₁
          · simp only [ha, ↓reduceDIte]; exact hg.1 ⟨a.1, ha⟩
          · simp only [ha, ↓reduceDIte]; rw [hnotA1_eq_v a ha]; exact hcL
        · by_cases ha : a.1 ∈ A₁ <;> by_cases hb : b.1 ∈ A₁
          · simp only [ha, hb, ↓reduceDIte]
            exact hg.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
          · simp only [ha, hb, ↓reduceDIte]
            intro heq
            exact hcNotImg (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, heq⟩)
          · simp only [ha, hb, ↓reduceDIte]
            intro heq
            exact hcNotImg (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, heq.symm⟩)
          · have hav : a.1 = v := hnotA1_eq_v a ha
            have hbv : b.1 = v := hnotA1_eq_v b hb
            exact absurd (hav.trans hbv.symm) (G.ne_of_adj hab)
      · intro ⟨g₁, c₁⟩ _ ⟨g₂, c₂⟩ _ heq
        have hvA2 : v ∈ A₂ := Finset.mem_compl.mpr hv
        have hc : c₁ = c₂ := by
          have := congrFun heq ⟨v, hvA2⟩
          simpa [hv_notA1] using this
        have hg : g₁ = g₂ := by
          funext a
          have ha2 : a.1 ∈ A₂ := hA1_sub a.2
          have := congrFun heq ⟨a.1, ha2⟩
          simpa [a.2] using this
        cases hg; cases hc; rfl
    rw [Finset.card_insert_of_notMem hv, pow_succ', ← mul_assoc]
    have hih := ih (fun w hw => hF w (Finset.mem_insert_of_mem hw))
    calc
      listColorCount (G.induce (A₁ : Set V)) (fun a => L a.1) * k * k ^ F.card
          ≤ listColorCount (G.induce (A₂ : Set V)) (fun a => L a.1) * k ^ F.card :=
            Nat.mul_le_mul_right _ hone
      _ ≤ listColorCount G L := hih

/-! ### Helper for Nonempty List Intersections -/

/-- Common colors `W_A = ⋂_{v ∈ A} L v` for a nonempty vertex subset `A`. -/
private noncomputable def commonColors {V α : Type*} [DecidableEq α] (L : V → Finset α)
    (A : Finset V) (hA : A.Nonempty) : Finset α :=
  (L hA.choose).filter (fun c => ∀ v ∈ A, c ∈ L v)

private lemma mem_commonColors {V α : Type*} [DecidableEq α] (L : V → Finset α)
    {A : Finset V} (hA : A.Nonempty) {c : α} :
    c ∈ commonColors L A hA ↔ ∀ v ∈ A, c ∈ L v := by
  simp only [commonColors, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact h hA.choose hA.choose_spec

private lemma card_commonColors_le {V α : Type*} [DecidableEq α] (L : V → Finset α)
    {A : Finset V} (hA : A.Nonempty) {M : ℕ} (hL : ∀ v, (L v).card = M) :
    (commonColors L A hA).card ≤ M := by
  calc
    (commonColors L A hA).card ≤ (L hA.choose).card := Finset.card_filter_le _ _
    _ = M := hL hA.choose

private lemma sdiff_commonColors_eq_biUnion {V α : Type*} [DecidableEq α] (L : V → Finset α)
    {A : Finset V} (hA : A.Nonempty) (S : Finset α) :
    S \ commonColors L A hA = A.biUnion (fun v => S \ L v) := by
  ext c
  simp only [Finset.mem_sdiff, mem_commonColors, Finset.mem_biUnion, not_forall]
  constructor
  · rintro ⟨hcS, v, hvA, hcv⟩
    exact ⟨v, hvA, hcS, hcv⟩
  · rintro ⟨v, hvA, hcS, hcv⟩
    exact ⟨hcS, v, hvA, hcv⟩

/-! ### Module D: Fixed-`m` Join Theorem -/

/-- **Theorem D (Fixed-`m` Join Theorem):**
For any finite simple graph `G` on `n ≥ 1` vertices, any `m ≥ 1`, and any
`p ≥ fixedMThreshold n m`, every `(p + m)`-assignment `L` of `K_p ∨ G` satisfies
`chromPolyCount (joinComplete p G) (p + m) ≤ listColorCount (joinComplete p G) L`. -/
theorem fixed_m_join_ecc {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m p : ℕ} (hn : 1 ≤ Fintype.card V) (hm : 1 ≤ m)
    (hp : fixedMThreshold (Fintype.card V) m ≤ p)
    (L : (Fin p ⊕ V) → Finset α) (hL : ∀ w, (L w).card = p + m) :
    chromPolyCount (joinComplete p G) (p + m) ≤ listColorCount (joinComplete p G) L := by
  classical
  set n := Fintype.card V
  let B : ℕ := n + 2 * m
  let D : ℕ := allredD n m
  let LV : V → Finset α := fun v => L (.inr v)
  let LU : Fin p → Finset α := fun u => L (.inl u)
  have hLV : ∀ v, (LV v).card = p + m := fun v => hL (.inr v)
  have hLU : ∀ u, (LU u).card = p + m := fun u => hL (.inl u)
  have hVne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  let W0 : Finset α := commonColors LV Finset.univ hVne
  let dV : ℕ := p + m - W0.card
  have hW0_le : W0.card ≤ p + m := card_commonColors_le LV hVne hLV
  -- Case 0: dV = 0 (all lists on V are identical to W0)
  by_cases hdV : dV = 0
  · have hW0_card : W0.card = p + m := by omega
    rw [chromPolyCount_joinComplete_add, listColorCount_joinComplete]
    have hterm : ∀ φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) LU,
        chromPolyCount G m ≤ listColorCount G (fun v => LV v \ Finset.univ.image φ) := by
      intro φ hφ
      have hge : m ≤ (W0 \ Finset.univ.image φ).card := by
        have h1 := Finset.le_card_sdiff (Finset.univ.image φ) W0
        rw [hW0_card, clique_coloring_card_image hφ] at h1
        omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hge
      apply chromPolyCount_le_listColorCount_of_subset G _ R hRcard
      intro v x hx
      have hx' := Finset.mem_sdiff.mp (hRsub hx)
      exact Finset.mem_sdiff.mpr ⟨(mem_commonColors LV hVne).mp hx'.1 v (Finset.mem_univ v), hx'.2⟩
    calc
      Nat.descFactorial (p + m) p * chromPolyCount G m
          ≤ listColorCount (⊤ : SimpleGraph (Fin p)) LU * chromPolyCount G m :=
            Nat.mul_le_mul_right _ (clique_listColorCount_ge p m LU (fun u => (hLU u).ge))
      _ = ∑ _φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) LU, chromPolyCount G m := by
            simp [listColorCount]
      _ ≤ ∑ φ ∈ listColorings (⊤ : SimpleGraph (Fin p)) LU,
            listColorCount G (fun v => LV v \ Finset.univ.image φ) :=
          Finset.sum_le_sum hterm
  -- Case 1: dV ≥ 1
  have hdV1 : 1 ≤ dV := by omega
  -- Define tight nonempty subsets T
  let tightSets : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun A =>
      ∃ hA : A.Nonempty,
        let dA := p + m - (commonColors LV A hA).card
        1 ≤ dA ∧ dA < D
  let ColU := listColorings (⊤ : SimpleGraph (Fin p)) LU
  let isBad : (Fin p → α) → Prop := fun φ =>
    ∃ A ∈ tightSets, ∃ hA : A.Nonempty,
      (Finset.univ.image φ \ commonColors LV A hA).card <
        p + m - (commonColors LV A hA).card
  let Bad := ColU.filter isBad
  let Good := ColU.filter (fun φ => ¬ isBad φ)
  -- Claim 1: For every good φ, m * P(G, L_φ) ≥ (m + 1) * P(G, m)
  have hClaim1 : ∀ φ ∈ Good,
      (m + 1) * chromPolyCount G m ≤
        m * listColorCount G (fun v => LV v \ Finset.univ.image φ) := by
    intro φ hφ
    rw [Finset.mem_filter] at hφ
    rcases hφ with ⟨hφ_col, hφ_good⟩
    let S : Finset α := Finset.univ.image φ
    have hS_card : S.card = p := clique_coloring_card_image hφ_col
    let Lφ : V → Finset α := fun v => LV v \ S
    -- Exact identity |Lφ v| = m + |S \ LV v|
    have hLφ_card : ∀ v : V, (Lφ v).card = m + (S \ LV v).card := by
      intro v
      have h1 := Finset.card_sdiff_add_card_inter (LV v) S
      have h2 := Finset.card_sdiff_add_card_inter S (LV v)
      rw [hLV v] at h1
      rw [Finset.inter_comm S (LV v), hS_card] at h2
      dsimp only [Lφ]
      omega
    let A : Finset V := Finset.univ.filter (fun v => (Lφ v).card < B)
    let F : Finset V := Aᶜ
    have hF_large : ∀ v ∈ F, Fintype.card V - 1 + 2 * m ≤ (Lφ v).card := by
      intro v hv
      have hnotA : ¬ (Lφ v).card < B := by
        have := Finset.mem_compl.mp hv
        simpa [A] using this
      omega
    by_cases hAe : A = ∅
    · -- Subcase 1a: A = ∅, so F = univ
      have hFuniv : F = Finset.univ := by simp [F, hAe]
      have hge : (2 * m) ^ n ≤ listColorCount G Lφ := by
        have hg := greedy_extend_induce G Lφ (2 * m) F hF_large
        have hAc : (Fᶜ : Finset V) = ∅ := by simp [hFuniv]
        have hcard1 : listColorCount (G.induce ((Fᶜ : Finset V) : Set V)) (fun a => Lφ a.1) = 1 := by
          have : IsEmpty {a // a ∈ ((Fᶜ : Finset V) : Set V)} := by
            rw [hAc]; exact ⟨fun x => by simpa using x.2⟩
          exact listColorCount_eq_one_of_isEmpty _ _
        rw [hcard1, one_mul, hFuniv, Finset.card_univ] at hg
        exact hg
      have hpow2 : 2 ≤ 2 ^ n := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      have h2P : 2 * chromPolyCount G m ≤ listColorCount G Lφ := by
        calc
          2 * chromPolyCount G m
              ≤ 2 * m ^ n := Nat.mul_le_mul_left 2 (chromPolyCount_le_pow G m)
          _ ≤ 2 ^ n * m ^ n := Nat.mul_le_mul_right _ hpow2
          _ = (2 * m) ^ n := (Nat.mul_pow 2 m n).symm
          _ ≤ listColorCount G Lφ := hge
      have hmul := Nat.mul_le_mul_left m h2P
      have h2m : m + 1 ≤ m * 2 := by omega
      calc
        (m + 1) * chromPolyCount G m
            ≤ (m * 2) * chromPolyCount G m := Nat.mul_le_mul_right _ h2m
        _ = m * (2 * chromPolyCount G m) := mul_assoc m 2 _
        _ ≤ m * listColorCount G Lφ := hmul
    · -- Subcase 1b: A ≠ ∅
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      let WA : Finset α := commonColors LV A hAne
      let dA : ℕ := p + m - WA.card
      have hWA_le : WA.card ≤ p + m := card_commonColors_le LV hAne hLV
      -- Show |S \ WA| < n * B and hence dA < D
      have hS_sdiff_WA : (S \ WA).card < n * B := by
        have h1 : (S \ WA).card ≤ ∑ v ∈ A, (S \ LV v).card := by
          rw [sdiff_commonColors_eq_biUnion LV hAne S]
          exact Finset.card_biUnion_le
        have h2 : ∀ v ∈ A, (S \ LV v).card < B - m := by
          intro v hv
          have hlt : (Lφ v).card < B := (Finset.mem_filter.mp hv).2
          have hcard := hLφ_card v
          omega
        have h3 : ∑ v ∈ A, (S \ LV v).card < A.card * (B - m) := by
          calc
            ∑ v ∈ A, (S \ LV v).card
                < ∑ _v ∈ A, (B - m) := Finset.sum_lt_sum_of_nonempty hAne h2
            _ = A.card * (B - m) := by rw [Finset.sum_const, smul_eq_mul]
        have hA_le_n : A.card ≤ n := Finset.card_le_univ A
        have hBm_le_B : B - m ≤ B := Nat.sub_le B m
        have h4 : A.card * (B - m) ≤ n * B := Nat.mul_le_mul hA_le_n hBm_le_B
        omega
      have hdA_lt_D : dA < D := by
        have hsum := Finset.card_sdiff_add_card_inter S WA
        have hinter_le : (S ∩ WA).card ≤ WA.card := Finset.card_le_card Finset.inter_subset_right
        have hD_def : D = n * B + m := rfl
        omega
      -- Show m ≤ (WA \ S).card
      have hWA_sdiff_S : m ≤ (WA \ S).card := by
        by_cases hdA0 : dA = 0
        · have hWA_card : WA.card = p + m := by omega
          have h1 := Finset.le_card_sdiff S WA
          rw [hWA_card, hS_card] at h1
          omega
        · have hAT : A ∈ tightSets := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hAne, ?_, ?_⟩
            · dsimp only [dA, WA] at hdA0; omega
            · exact hdA_lt_D
          have hge_dA : dA ≤ (S \ WA).card := by
            by_contra hlt
            push Not at hlt
            exact hφ_good ⟨A, hAT, hAne, hlt⟩
          have h1 := Finset.card_sdiff_add_card_inter WA S
          have h2 := Finset.card_sdiff_add_card_inter S WA
          rw [Finset.inter_comm S WA, hS_card] at h2
          omega
      -- Pick an m-subset R0 ⊆ WA \ S
      obtain ⟨R0, hR0_sub, hR0_card⟩ := Finset.exists_subset_card_eq hWA_sdiff_S
      have hR0_in_Lφ : ∀ v ∈ A, R0 ⊆ Lφ v := by
        intro v hv x hx
        have hx' := Finset.mem_sdiff.mp (hR0_sub hx)
        exact Finset.mem_sdiff.mpr ⟨(mem_commonColors LV hAne).mp hx'.1 v hv, hx'.2⟩
      by_cases hFe : F = ∅
      · -- Subcase 1b(ii): F = ∅, so A = univ and WA = W0
        have hAuniv : A = Finset.univ := by
          have : (Aᶜ : Finset V) = ∅ := hFe
          simpa using congrArg Compl.compl this
        have hR0_all : ∀ v : V, R0 ⊆ Lφ v := fun v => hR0_in_Lφ v (hAuniv ▸ Finset.mem_univ v)
        -- Exhibit v* ∈ V and c* ∈ Lφ v* \ R0
        have hex_vc : ∃ vstar : V, ∃ cstar : α, cstar ∈ Lφ vstar ∧ cstar ∉ R0 := by
          by_cases hgt : m < (WA \ S).card
          · obtain ⟨cstar, hcstar⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (by omega : R0.card < (WA \ S).card)
            have ⟨vstar, hvstar⟩ := hAne
            have hc' := Finset.mem_sdiff.mp hcstar.1
            exact ⟨vstar, cstar,
              Finset.mem_sdiff.mpr ⟨(mem_commonColors LV hAne).mp hc'.1 vstar hvstar, hc'.2⟩,
              hcstar.2⟩
          · -- |WA \ S| = m, and since A = univ, WA = W0 so dA = dV ≥ 1
            have hWA_eq_W0 : WA = W0 := by
              ext x
              simp only [WA, W0, mem_commonColors, hAuniv]
            have hdA1 : 1 ≤ dA := by
              have : WA.card = W0.card := congrArg Finset.card hWA_eq_W0
              omega
            have hS_not_sub : 1 ≤ (S \ WA).card := by
              have h1 := Finset.card_sdiff_add_card_inter WA S
              have h2 := Finset.card_sdiff_add_card_inter S WA
              rw [Finset.inter_comm S WA, hS_card] at h2
              omega
            have hne_sdiff : (S \ WA).Nonempty := Finset.card_pos.mp (by omega)
            rw [sdiff_commonColors_eq_biUnion LV hAne S] at hne_sdiff
            obtain ⟨c, hc⟩ := hne_sdiff
            rw [Finset.mem_biUnion] at hc
            rcases hc with ⟨vstar, _, hcv⟩
            have hpos : 1 ≤ (S \ LV vstar).card := Finset.card_pos.mpr ⟨c, hcv⟩
            have hcard_lt : R0.card < (Lφ vstar).card := by
              have := hLφ_card vstar
              omega
            obtain ⟨cstar, hcstar⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
            exact ⟨vstar, cstar, hcstar.1, hcstar.2⟩
        rcases hex_vc with ⟨vstar, cstar, hcstar_mem, hcstar_notR0⟩
        -- Two disjoint collections of proper Lφ-colorings of G:
        -- S1: all proper colorings into R0 (size P(G, m))
        -- S2: vstar ↦ cstar and V \ {vstar} → R0 (size P(G - vstar, m))
        let A' : Finset V := Finset.univ.erase vstar
        let S1 : Finset (V → α) := listColorings G (fun _ => R0)
        let extFn : ({v // v ∈ (A' : Set V)} → α) → (V → α) := fun g v =>
          if hv : v = vstar then cstar else g ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
        have hext_inj : Function.Injective extFn := by
          intro g₁ g₂ heq
          funext a
          have hne : a.1 ≠ vstar := (Finset.mem_erase.mp a.2).1
          have := congrFun heq a.1
          simpa [extFn, hne] using this
        let S2 : Finset (V → α) :=
          (listColorings (G.induce (A' : Set V)) (fun _ => R0)).image extFn
        have hS1_sub : S1 ⊆ listColorings G Lφ := by
          intro f hf
          rw [mem_listColorings] at hf ⊢
          exact ⟨fun v => hR0_all v (hf.1 v), hf.2⟩
        have hS2_sub : S2 ⊆ listColorings G Lφ := by
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
          rw [mem_listColorings] at hg ⊢
          refine ⟨fun v => ?_, fun u v huv => ?_⟩
          · by_cases hv : v = vstar
            · subst hv; simpa [extFn] using hcstar_mem
            · simp only [extFn, hv, ↓reduceDIte]
              exact hR0_all v (hg.1 ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩)
          · by_cases hu : u = vstar <;> by_cases hv : v = vstar
            · exact absurd (hu.trans hv.symm) (G.ne_of_adj huv)
            · simp only [extFn, hu, hv, ↓reduceDIte]
              intro heq
              exact hcstar_notR0
                (heq ▸ hg.1 ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩)
            · simp only [extFn, hu, hv, ↓reduceDIte]
              intro heq
              exact hcstar_notR0
                (heq.symm ▸ hg.1 ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩)
            · simp only [extFn, hu, hv, ↓reduceDIte]
              exact hg.2 ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩
                ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩ huv
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          rcases Finset.mem_image.mp hf2 with ⟨g, _, rfl⟩
          have hv : extFn g vstar ∈ R0 := (mem_listColorings.mp hf1).1 vstar
          simp only [extFn, ↓reduceDIte] at hv
          exact hcstar_notR0 hv
        have hS1_card : S1.card = chromPolyCount G m :=
          listColorCount_const_eq_chromPolyCount G R0 hR0_card
        have hS2_card : S2.card = chromPolyCount (G.induce (A' : Set V)) m := by
          rw [Finset.card_image_of_injective _ hext_inj]
          exact listColorCount_const_eq_chromPolyCount (G.induce (A' : Set V)) R0 hR0_card
        have hcount_ge : chromPolyCount G m + chromPolyCount (G.induce (A' : Set V)) m ≤
            listColorCount G Lφ := by
          rw [← hS1_card, ← hS2_card, ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
        have hrestrict := chromPolyCount_le_induce_mul_pow G A' m
        have hAc_card : (A'ᶜ).card = 1 := by
          have : A'ᶜ = {vstar} := by
            ext x
            simp [A']
          rw [this, Finset.card_singleton]
        rw [hAc_card, pow_one] at hrestrict
        have hmul := Nat.mul_le_mul_left m hcount_ge
        rw [mul_add, mul_comm m (chromPolyCount (G.induce (A' : Set V)) m)] at hmul
        have hadd : m * chromPolyCount G m + chromPolyCount G m ≤
            m * chromPolyCount G m + chromPolyCount (G.induce (A' : Set V)) m * m :=
          Nat.add_le_add_left hrestrict _
        have hstep : (m + 1) * chromPolyCount G m =
            m * chromPolyCount G m + chromPolyCount G m := by ring
        exact le_trans hstep.le (le_trans hadd hmul)
      · -- Subcase 1b(i): F ≠ ∅
        have hF_pos : 1 ≤ F.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hFe)
        have hFc_eq : Fᶜ = A := compl_compl A
        have hge_induce :
            chromPolyCount (G.induce (A : Set V)) m ≤
              listColorCount (G.induce (A : Set V)) (fun a => Lφ a.1) := by
          apply chromPolyCount_le_listColorCount_of_subset _ _ R0 hR0_card
          intro a
          exact hR0_in_Lφ a.1 a.2
        have hg := greedy_extend_induce G Lφ (2 * m) F hF_large
        rw [hFc_eq] at hg
        have hpow2 : 2 ≤ 2 ^ F.card := by
          calc
            2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ F.card := Nat.pow_le_pow_right (by omega) hF_pos
        have hrestrict := chromPolyCount_le_induce_mul_pow G A m
        have h2P : 2 * chromPolyCount G m ≤ listColorCount G Lφ := by
          calc
            2 * chromPolyCount G m
                ≤ 2 * (chromPolyCount (G.induce (A : Set V)) m * m ^ F.card) :=
                  Nat.mul_le_mul_left 2 hrestrict
            _ = chromPolyCount (G.induce (A : Set V)) m * (2 * m ^ F.card) := by ring
            _ ≤ chromPolyCount (G.induce (A : Set V)) m * (2 ^ F.card * m ^ F.card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow2)
            _ = chromPolyCount (G.induce (A : Set V)) m * (2 * m) ^ F.card := by
                rw [← Nat.mul_pow]
            _ ≤ listColorCount (G.induce (A : Set V)) (fun a => Lφ a.1) * (2 * m) ^ F.card :=
                Nat.mul_le_mul_right _ hge_induce
            _ ≤ listColorCount G Lφ := hg
        have hmul := Nat.mul_le_mul_left m h2P
        have h2m : m + 1 ≤ m * 2 := by omega
        calc
          (m + 1) * chromPolyCount G m
              ≤ (m * 2) * chromPolyCount G m := Nat.mul_le_mul_right _ h2m
          _ = m * (2 * chromPolyCount G m) := mul_assoc m 2 _
          _ ≤ m * listColorCount G Lφ := hmul
  -- Claim 2: (m + 1) * |Good| ≥ m * |ColU|
  have hClaim2 : m * ColU.card ≤ (m + 1) * Good.card := by
    have hp_minus_D : 2 ^ (n + 1) * D * m * (m + 1) ≤ p - D := by
      have : D + 2 ^ (n + 1) * D * m * (m + 1) ≤ p := hp
      omega
    have hD_pos : 1 ≤ D := by
      have : D = n * (n + 2 * m) + m := rfl
      omega
    have h2pow_pos : 2 ≤ 2 ^ (n + 1) := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp_ge_switch : D + 2 * D * m ≤ p := by
      have h1 : 2 * D * m ≤ 2 ^ (n + 1) * D * m :=
        Nat.mul_le_mul_right m (Nat.mul_le_mul_right D h2pow_pos)
      have h2 : 2 ^ (n + 1) * D * m ≤ 2 ^ (n + 1) * D * m * (m + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have : D + 2 ^ (n + 1) * D * m * (m + 1) ≤ p := hp
      omega
    -- Union bound over A ∈ tightSets
    let badFor : Finset V → Finset (Fin p → α) := fun A =>
      if hA : A.Nonempty then
        ColU.filter (fun φ =>
          (Finset.univ.image φ \ commonColors LV A hA).card <
            p + m - (commonColors LV A hA).card)
      else ∅
    have hBad_sub : Bad ⊆ tightSets.biUnion badFor := by
      intro φ hφ
      rw [Finset.mem_filter] at hφ
      rcases hφ with ⟨hφ_col, A, hAT, hAne, hlt⟩
      rw [Finset.mem_biUnion]
      refine ⟨A, hAT, ?_⟩
      simp only [badFor, hAne, ↓reduceDIte, Finset.mem_filter]
      exact ⟨hφ_col, hlt⟩
    have hBad_le : Bad.card ≤ ∑ A ∈ tightSets, (badFor A).card :=
      le_trans (Finset.card_le_card hBad_sub) Finset.card_biUnion_le
    have hterm_bad : ∀ A ∈ tightSets, (p - D) * (badFor A).card ≤ 2 * D * m * ColU.card := by
      intro A hAT
      rw [Finset.mem_filter] at hAT
      rcases hAT with ⟨_, hAne, hd1, hdD⟩
      simp only [badFor, hAne, ↓reduceDIte]
      have hWA_le : (commonColors LV A hAne).card ≤ p + m :=
        card_commonColors_le LV hAne hLV
      have hWA_card : (commonColors LV A hAne).card =
          p + m - (p + m - (commonColors LV A hAne).card) := by omega
      exact kp_switching_bound LU (commonColors LV A hAne) hLU hWA_card hd1 hdD.le hp_ge_switch
    have hT_card : tightSets.card ≤ 2 ^ n := by
      calc
        tightSets.card ≤ (Finset.univ : Finset V).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ n := by rw [Finset.card_powerset, Finset.card_univ]
    have hBad_bound : (p - D) * Bad.card ≤ 2 ^ (n + 1) * D * m * ColU.card := by
      calc
        (p - D) * Bad.card
            ≤ (p - D) * ∑ A ∈ tightSets, (badFor A).card := Nat.mul_le_mul_left _ hBad_le
        _ = ∑ A ∈ tightSets, (p - D) * (badFor A).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _A ∈ tightSets, (2 * D * m * ColU.card) := Finset.sum_le_sum hterm_bad
        _ = tightSets.card * (2 * D * m * ColU.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ n * (2 * D * m * ColU.card) := Nat.mul_le_mul_right _ hT_card
        _ = 2 ^ (n + 1) * D * m * ColU.card := by
            rw [pow_succ]
            ring
    have hpD_pos : 0 < p - D := by
      have hprod_pos : 0 < 2 ^ (n + 1) * D * m * (m + 1) := by
        apply Nat.mul_pos
        · apply Nat.mul_pos
          · apply Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
          · omega
        · omega
      omega
    have hBad_cancel : (m + 1) * Bad.card ≤ ColU.card := by
      apply Nat.le_of_mul_le_mul_left _ hpD_pos
      calc
        (p - D) * ((m + 1) * Bad.card)
            = (m + 1) * ((p - D) * Bad.card) := by ring
        _ ≤ (m + 1) * (2 ^ (n + 1) * D * m * ColU.card) := Nat.mul_le_mul_left _ hBad_bound
        _ = (2 ^ (n + 1) * D * m * (m + 1)) * ColU.card := by ring
        _ ≤ (p - D) * ColU.card := Nat.mul_le_mul_right _ hp_minus_D
    have hpart : Bad.card + Good.card = ColU.card :=
      Finset.card_filter_add_card_filter_not _
    have h1 : (m + 1) * Bad.card + (m + 1) * Good.card = m * ColU.card + ColU.card := by
      rw [← mul_add, hpart, add_mul, one_mul]
    omega
  -- Conclusion of Theorem D
  rw [chromPolyCount_joinComplete_add, listColorCount_joinComplete]
  have hGood_sub : Good ⊆ ColU := Finset.filter_subset _ _
  have hm_ge :
      m * (ColU.card * chromPolyCount G m) ≤
        m * ∑ φ ∈ ColU, listColorCount G (fun v => LV v \ Finset.univ.image φ) := by
    calc
      m * (ColU.card * chromPolyCount G m)
          = (m * ColU.card) * chromPolyCount G m := (mul_assoc _ _ _).symm
      _ ≤ ((m + 1) * Good.card) * chromPolyCount G m := Nat.mul_le_mul_right _ hClaim2
      _ = Good.card * ((m + 1) * chromPolyCount G m) := by ring
      _ = ∑ _φ ∈ Good, (m + 1) * chromPolyCount G m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ φ ∈ Good, m * listColorCount G (fun v => LV v \ Finset.univ.image φ) :=
          Finset.sum_le_sum hClaim1
      _ ≤ ∑ φ ∈ ColU, m * listColorCount G (fun v => LV v \ Finset.univ.image φ) :=
          Finset.sum_le_sum_of_subset hGood_sub
      _ = m * ∑ φ ∈ ColU, listColorCount G (fun v => LV v \ Finset.univ.image φ) :=
          (Finset.mul_sum _ _ _).symm
  have hcancel : ColU.card * chromPolyCount G m ≤
      ∑ φ ∈ ColU, listColorCount G (fun v => LV v \ Finset.univ.image φ) :=
    Nat.le_of_mul_le_mul_left hm_ge (by omega)
  have hclique : Nat.descFactorial (p + m) p ≤ ColU.card :=
    clique_listColorCount_ge p m LU (fun u => (hLU u).ge)
  exact le_trans (Nat.mul_le_mul_right _ hclique) hcancel

/-! ### Final Assembly: Resolution of the Allred–Mudrock Conjecture (`conj:join`) -/

/-- **Explicit Quantitative Allred–Mudrock Join Theorem:**
For every finite simple graph `G`, every `p ≥ allredMudrockThreshold |V| |E|`, every `M : ℕ`,
and every `M`-assignment `L` of `K_p ∨ G`,
`chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L`. -/
theorem allred_mudrock_join_explicit
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (hp : allredMudrockThreshold (Fintype.card V) G.edgeFinset.card ≤ p)
    (M : ℕ) {α : Type*} [DecidableEq α]
    (L : (Fin p ⊕ V) → Finset α) (hL : ∀ w, (L w).card = M) :
    chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L := by
  by_cases hn0 : Fintype.card V = 0
  · -- Empty graph G: K_p ∨ ∅ ≅ K_p is ECC for every p
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    by_cases hMp : M < p
    · rw [chromPolyCount_joinComplete_lt hMp G]
      exact Nat.zero_le _
    · obtain ⟨m, rfl⟩ : ∃ m, M = p + m := ⟨M - p, by omega⟩
      apply join_preserve G p m _ L hL
      intro L' _
      rw [chromPolyCount, listColorCount_eq_one_of_isEmpty, listColorCount_eq_one_of_isEmpty]
  · have hn1 : 1 ≤ Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hn1
    have hp' : fixedMThreshold (Fintype.card V) (2 ^ (G.edgeFinset.card + 1)) ≤ p := by
      simpa [allredMudrockThreshold, hn0] using hp
    -- Case 1: M < p
    by_cases hMp : M < p
    · rw [chromPolyCount_joinComplete_lt hMp G]
      exact Nat.zero_le _
    -- Write M = p + m
    obtain ⟨m, rfl⟩ : ∃ m, M = p + m := ⟨M - p, by omega⟩
    -- Case 2: m = 0 (M = p)
    by_cases hm0 : m = 0
    · subst hm0
      rw [chromPolyCount_joinComplete_add, chromPolyCount_zero_of_nonempty G, mul_zero]
      exact Nat.zero_le _
    have hm1 : 1 ≤ m := by omega
    -- Case 3: 1 ≤ m < M0 vs Case 4: m ≥ M0 = 2^(e + 1)
    by_cases hmM0 : m < 2 ^ (G.edgeFinset.card + 1)
    · have hp_m : fixedMThreshold (Fintype.card V) m ≤ p :=
        le_trans (fixedMThreshold_mono hmM0.le) hp'
      exact fixed_m_join_ecc G hn1 hm1 hp_m L hL
    · push Not at hmM0
      apply join_preserve G p m _ L hL
      intro L' hL'
      exact donner_threshold G hmM0 L' hL'

/-- **Allred–Mudrock Conjecture (`conj:join`, `arXiv:2505.05662`):**
For every finite simple graph `G`, there exists a positive integer `p` such that `K_p ∨ G`
is enumeratively chromatic-choosable: for every `M : ℕ` and every `M`-assignment `L`,
`P(K_p ∨ G, M) ≤ P(K_p ∨ G, L)`. -/
theorem allred_mudrock_join_conjecture
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ p : ℕ, 0 < p ∧ ∀ (M : ℕ) {α : Type*} [DecidableEq α]
      (L : (Fin p ⊕ V) → Finset α),
      (∀ w, (L w).card = M) →
      chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L := by
  refine ⟨allredMudrockThreshold (Fintype.card V) G.edgeFinset.card, ?_, ?_⟩
  · unfold allredMudrockThreshold fixedMThreshold allredD
    split_ifs with h
    · omega
    · dsimp only
      have : 1 ≤ 2 ^ (G.edgeFinset.card + 1) := Nat.one_le_pow _ _ (by omega)
      omega
  · intro M α _ L hL
    exact allred_mudrock_join_explicit G le_rfl M L hL

/-- **Exact Minimum Attainment (`P_ℓ(K_p ∨ G, M) = P(K_p ∨ G, M)`):**
For every finite simple graph `G`, there exists `p > 0` such that for every `M : ℕ`,
`chromPolyCount (joinComplete p G) M` is both a lower bound on `listColorCount (joinComplete p G) L`
over all `M`-assignments `L` (over any color universe `α`) and is attained by an explicit
`M`-assignment, hence equals the list color function `sInf { P(K_p ∨ G, L) | L is an M-assignment }`. -/
theorem allred_mudrock_join_eq_inf
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ p : ℕ, 0 < p ∧ ∀ M : ℕ,
      (∀ {α : Type*} [DecidableEq α] (L : (Fin p ⊕ V) → Finset α),
        (∀ w, (L w).card = M) →
        chromPolyCount (joinComplete p G) M ≤ listColorCount (joinComplete p G) L) ∧
      sInf {k : ℕ | ∃ L : (Fin p ⊕ V) → Finset ℕ,
        (∀ w, (L w).card = M) ∧ listColorCount (joinComplete p G) L = k} =
        chromPolyCount (joinComplete p G) M := by
  let p := allredMudrockThreshold (Fintype.card V) G.edgeFinset.card
  have hp_pos : 0 < p := by
    dsimp only [p, allredMudrockThreshold, fixedMThreshold, allredD]
    split_ifs with h
    · omega
    · have : 1 ≤ 2 ^ (G.edgeFinset.card + 1) := Nat.one_le_pow _ _ (by omega)
      omega
  refine ⟨p, hp_pos, fun M => ⟨fun L hL => allred_mudrock_join_explicit G le_rfl M L hL, ?_⟩⟩
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨fun _ => Finset.range M, fun _ => Finset.card_range M, rfl⟩
  · apply le_csInf
    · exact ⟨chromPolyCount (joinComplete p G) M,
        fun _ => Finset.range M, fun _ => Finset.card_range M, rfl⟩
    · rintro k ⟨L, hL, rfl⟩
      exact allred_mudrock_join_explicit G le_rfl M L hL

#print axioms chromPolyCount_eq_card_coloring
#print axioms join_preserve
#print axioms donner_threshold
#print axioms kp_switching_bound
#print axioms fixed_m_join_ecc
#print axioms allred_mudrock_join_explicit
#print axioms allred_mudrock_join_conjecture
#print axioms allred_mudrock_join_eq_inf

end OpenMathProof.AllredMudrock
