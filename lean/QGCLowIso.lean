import QGCLowRange
import QGCFUnl

/-! # Isomorphism classes of partial orders

`Ω ⊆ orders n` is now any set of orders that contains a member of every isomorphism class, for example one
representative of each class. The term `log₂ n! / n² → 0` is added on the right, as in the text. -/

namespace QGCLow
open Finset QGCF MeasureTheory Filter
open scoped Classical Real Topology
noncomputable section

variable {n : ℕ}

/-- Every partial order on `n` points is isomorphic to a member of `Ω`. -/
def Meets (Ω : Finset (Rel n)) : Prop := ∀ r ∈ orders n, ∃ q ∈ Ω, ∃ τ : Equiv.Perm (Fin n), relab τ q = r

/-- A choice of representatives of the classes in `unl n` meets every class. -/
theorem meets_rep (rep : Finset (Rel n) → Rel n) (h : ∀ q ∈ unl n, rep q ∈ q) :
    Meets ((unl n).image rep) := by
  intro r hr
  have h1 : cls r ∈ unl n := mem_image_of_mem _ hr
  obtain ⟨τ, hτ⟩ := mem_cls.1 (h _ h1)
  refine ⟨rep (cls r), mem_image_of_mem _ h1, τ⁻¹, ?_⟩
  rw [← hτ, relab_relab, inv_mul_cancel, relab_one]

theorem S_act (c : ℕ → ℝ) (r : Rel n) : S c r = act n c 0 r := by
  unfold S act; ring

theorem S_relab (c : ℕ → ℝ) (τ : Equiv.Perm (Fin n)) (r : Rel n) : S c (relab τ r) = S c r := by
  rw [S_act, S_act, act_relab]

/-- A class has at most `n!` members. -/
theorem sum_le_fact {Ω : Finset (Rel n)} (hΩ : Meets Ω) (w : Rel n → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hinv : ∀ (τ : Equiv.Perm (Fin n)) r, w (relab τ r) = w r) :
    ∑ r ∈ orders n, w r ≤ (n.factorial : ℝ) * ∑ r ∈ Ω, w r := by
  have hsub : orders n ⊆ (Ω ×ˢ (univ : Finset (Equiv.Perm (Fin n)))).image fun p => relab p.2 p.1 := by
    intro r hr
    obtain ⟨q, hq, τ, h⟩ := hΩ r hr
    exact mem_image.2 ⟨(q, τ), mem_product.2 ⟨hq, mem_univ _⟩, h⟩
  calc ∑ r ∈ orders n, w r
      ≤ ∑ r ∈ (Ω ×ˢ (univ : Finset (Equiv.Perm (Fin n)))).image fun p => relab p.2 p.1, w r :=
        sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hw r
    _ ≤ ∑ p ∈ Ω ×ˢ (univ : Finset (Equiv.Perm (Fin n))), w (relab p.2 p.1) :=
        sum_image_le_of_nonneg fun p _ => hw _
    _ = ∑ q ∈ Ω, ∑ _τ : Equiv.Perm (Fin n), w q := by
        rw [sum_product]; exact sum_congr rfl fun q _ => sum_congr rfl fun τ _ => hinv τ q
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_sum]

/-- A set that meets every class dominates with the factor `n!`. -/
theorem dom_fact {Ω : Finset (Rel n)} (hΩ : Meets Ω) : Dom (n.factorial : ℝ) Ω := fun c y D =>
  (sum_le_sum_of_subset_of_nonneg (bip_orders n) fun r _ _ => (Real.exp_pos _).le).trans
    (sum_le_fact hΩ (fun r => Real.exp (-(y * (S c r + D)))) (fun r => (Real.exp_pos _).le)
      fun τ r => by simp only [S_relab])

theorem fact_lim : Tendsto (fun n : ℕ => Real.logb 2 (n.factorial : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    refine Eventually.of_forall fun n => lt_of_lt_of_le ha (div_nonneg ?_ (by positivity))
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast n.factorial_pos)
  · intro a ha
    filter_upwards [asymp 0 (a / 2) le_rfl (half_pos ha), eventually_ge_atTop 1] with n hA hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := Real.one_le_rpow one_le_two (by linarith)
    rw [zero_mul, Real.rpow_zero, mul_one] at hA
    have h4 : ((n.factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a / 2 * (n : ℝ) ^ 2) :=
      h2.trans ((le_mul_of_one_le_left (by positivity) h3).trans hA)
    have h5 := (Real.logb_le_iff_le_rpow one_lt_two
      (by exact_mod_cast n.factorial_pos : (0 : ℝ) < (n.factorial : ℝ))).2 h4
    rw [div_lt_iff₀ (by positivity)]
    have : 0 < a * (n : ℝ) ^ 2 := by positivity
    linarith

/-- **Isomorphism classes**: one representative `rep n q` for each class `q`. All theorems for `Good` families
(`weak_coupling`, `small_classes`, `part_c`) hold for the sum over isomorphism classes. -/
theorem good_iso (rep : ∀ n, Finset (Rel n) → Rel n) (h : ∀ n, ∀ q ∈ unl n, rep n q ∈ q) :
    Good (fun n => (unl n).image (rep n)) fun n => (n.factorial : ℝ) where
  ne n := by
    refine Nonempty.image ⟨cls ∅, mem_image_of_mem _ (bip_orders n (empty_bip n))⟩ _
  sub n := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hq
    obtain ⟨τ, hτ⟩ := mem_cls.1 (h n _ hq)
    rw [← hτ]; exact mem_orders.2 (isOrd_relab τ (mem_orders.1 hs))
  pos n := by exact_mod_cast n.factorial_pos
  dom n := dom_fact (meets_rep (rep n) (h n))
  lim := fact_lim

/-- The sum over the representatives is the sum over the classes. -/
theorem Z_iso (rep : Finset (Rel n) → Rel n) (h : ∀ q ∈ unl n, rep q ∈ q) (c : ℕ → ℝ) (b : ℝ) :
    Z ((unl n).image rep) c b = ∑ q ∈ unl n, Complex.exp (Complex.I * b * S c (rep q)) := by
  have hc : ∀ q ∈ unl n, cls (rep q) = q := by
    intro q hq
    obtain ⟨s, -, rfl⟩ := mem_image.1 hq
    obtain ⟨τ, hτ⟩ := mem_cls.1 (h _ hq)
    rw [← hτ, cls_relab]
  unfold Z
  refine sum_image fun q hq q' hq' e => ?_
  rw [← hc q hq, ← hc q' hq', e]

/-- **Theorem 1 (b) for the link action on isomorphism classes** (causal sets without labels). -/
theorem link_action_iso (rep : ∀ n, Finset (Rel n) → Rel n) (h : ∀ n, ∀ q ∈ unl n, rep n q ∈ q)
    {φ η : ℝ} (hφ : 0 < φ) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop, volume.real {b : ℝ | b ∈ Set.Icc (-φ) φ ∧
      ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * (Nj (rep n q) 0 : ℝ))‖ <
        (2 : ℝ) ^ ((1 / 4 - η) * (n : ℝ) ^ 2)} ≤ 0.284 * (φ / η) * (2 * φ) := by
  filter_upwards [bad_of_C (good_iso rep h) (c := cLink) (by simp [cLink]) (C_link (good_iso rep h))
    const_link hφ hη hη', eventually_ge_atTop 1] with n h1 hn
  simpa only [Bad, Z_iso (rep n) (h n), S_link hn] using h1

end

end QGCLow
#print axioms QGCLow.good_iso
#print axioms QGCLow.link_action_iso
