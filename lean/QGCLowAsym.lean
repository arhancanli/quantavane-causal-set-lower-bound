import QGCLowCount

/-! # Theorem 1 (a), (b) and the corollary on small classes -/

namespace QGCLow
open Finset QGCF MeasureTheory Filter
open scoped Classical Real Topology
noncomputable section

/-- The limit `n → ∞`, then `y → 0`. -/
theorem asym_aux {a X k : ℕ → ℝ} {a0 C φ ε : ℝ} (ha : Tendsto a atTop (𝓝 a0)) (ha0 : 0 < a0)
    (hk : Tendsto k atTop (𝓝 0)) (hφ : 0 < φ) (hε : 0 < ε)
    (hX : ∀ᶠ n in atTop, ∀ y : ℝ, 0 < y →
      a n * X n ≤ π * (φ ^ 2 + y ^ 2) / y * (k n + C * y / Real.log 2)) :
    ∀ᶠ n in atTop, X n / (2 * φ) ≤ π * C / (2 * Real.log 2) * (φ / a0) + ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG : Tendsto (fun y : ℝ => π * (φ ^ 2 + y ^ 2) * C / (Real.log 2 * (2 * φ * a0))) (𝓝[>] 0)
      (𝓝 (π * C / (2 * Real.log 2) * (φ / a0))) := by
    have h : Continuous fun y : ℝ => π * (φ ^ 2 + y ^ 2) * C / (Real.log 2 * (2 * φ * a0)) :=
      Continuous.div_const (by fun_prop) _
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e : π * (φ ^ 2 + (0 : ℝ) ^ 2) * C / (Real.log 2 * (2 * φ * a0)) =
        π * C / (2 * Real.log 2) * (φ / a0) := by field_simp; try ring
    rw [e] at h1; exact h1
  obtain ⟨y, hy1, hy2⟩ :=
    ((hG.eventually_lt_const (lt_add_of_pos_right _ hε)).and self_mem_nhdsWithin).exists
  have hy : 0 < y := hy2
  have hR : Tendsto (fun n => π * (φ ^ 2 + y ^ 2) / y * (k n + C * y / Real.log 2) / (a n * (2 * φ)))
      atTop (𝓝 (π * (φ ^ 2 + y ^ 2) / y * (0 + C * y / Real.log 2) / (a0 * (2 * φ)))) :=
    ((hk.add_const _).const_mul _).div (ha.mul_const _) (by positivity)
  have e : π * (φ ^ 2 + y ^ 2) / y * (0 + C * y / Real.log 2) / (a0 * (2 * φ)) =
      π * (φ ^ 2 + y ^ 2) * C / (Real.log 2 * (2 * φ * a0)) := by
    rw [zero_add]; field_simp
  rw [e] at hR
  filter_upwards [hX, hR.eventually_lt_const hy1, ha.eventually_const_lt ha0] with n h1 h2 h3
  have h4 := mul_le_mul_of_nonneg_right (h1 y hy) (by positivity : (0 : ℝ) ≤ 2 * φ)
  refine le_trans ?_ h2.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The same with `lim sup C_n ≤ C`. -/
theorem asym_aux' {a X k : ℕ → ℝ} {D : ℕ → ℝ} {a0 C φ ε : ℝ} (ha : Tendsto a atTop (𝓝 a0)) (ha0 : 0 < a0)
    (hk : Tendsto k atTop (𝓝 0)) (hφ : 0 < φ) (hε : 0 < ε)
    (hD : ∀ C' > C, ∀ᶠ n in atTop, D n ≤ C')
    (hX : ∀ᶠ n in atTop, ∀ y : ℝ, 0 < y →
      a n * X n ≤ π * (φ ^ 2 + y ^ 2) / y * (k n + D n * y / Real.log 2)) :
    ∀ᶠ n in atTop, X n / (2 * φ) ≤ π * C / (2 * Real.log 2) * (φ / a0) + ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨q, hq⟩ : ∃ q, q = π / (2 * Real.log 2) * (φ / a0) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have h1 := asym_aux (C := C + ε / 2 / q) ha ha0 hk hφ (half_pos hε) (X := X) (by
    filter_upwards [hX, hD (C + ε / 2 / q) (lt_add_of_pos_right _ (by positivity))] with n h2 h3 y hy
    refine (h2 y hy).trans ?_
    gcongr)
  filter_upwards [h1] with n hn
  refine hn.trans (le_of_eq ?_)
  have e1 : π * (C + ε / 2 / q) / (2 * Real.log 2) * (φ / a0) = (C + ε / 2 / q) * q := by
    rw [hq]; ring
  have e2 : π * C / (2 * Real.log 2) * (φ / a0) = C * q := by rw [hq]; ring
  rw [e1, e2, add_mul, div_mul_cancel₀ _ hq0.ne']; ring

/-- **Theorem 1 (a).** For every `n ≥ 1` and `φ > 0` the mean of `κ_n - F_n` over `[-φ, φ]` is at most
`π (κ'_n + C_n φ / ln 2)`. -/
theorem mean_all_n {n : ℕ} (hn : 1 ≤ n) {Ω : Finset (Rel n)} (hΩ : bip n ⊆ Ω) {c : ℕ → ℝ} (hc : 0 ≤ c 0)
    {φ : ℝ} (hφ : 0 < φ) :
    (∫ x in Set.Icc (-φ) φ, (kap Ω - F Ω c x)) / (2 * φ) ≤
      π * (kap' Ω + Cn Ω c * φ / Real.log 2) := by
  have h := (mean_bound (φ := φ) hn ⟨∅, hΩ (empty_bip n)⟩ one_pos (dom_one hΩ) hc hφ).2
  rw [Real.logb_one, zero_div, add_zero] at h
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  have : π * (φ ^ 2 + φ ^ 2) / φ = π * (2 * φ) := by field_simp; try ring
  rw [this]; ring

/-- **Theorem 1 (b).** `Good Ω W`: all labelled orders, the naturally labelled ones, or representatives of the isomorphism
classes, coefficients `c n j` (they may depend on `n`) with `c n 0 ≥ 0` and `lim sup C_n ≤ C`. For fixed `φ > 0`:
the mean of `κ_n - F_n ≥ 0` over `[-φ, φ]` is at most `π C φ / (2 ln 2) + o(1)`; and for `0 < η ≤ 1/4` the couplings
with `|Z(b)| < 2 ^ ((1/4 - η) n²)` have relative measure at most `π C / (2 ln 2) · φ / η + o(1)`. -/
theorem weak_coupling {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W)
    {c : ℕ → ℕ → ℝ} (hc : ∀ n, 0 ≤ c n 0) {C : ℝ}
    (hC : ∀ C' > C, ∀ᶠ n in atTop, Cn (Ω n) (c n) ≤ C') {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 < ε) :
    (∀ᶠ n in atTop, (∫ x in Set.Icc (-φ) φ, (kap (Ω n) - F (Ω n) (c n) x)) / (2 * φ) ≤
      π * C / (2 * Real.log 2) * φ + ε) ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ᶠ n in atTop,
      volume.real (Bad (Ω n) (c n) φ η) / (2 * φ) ≤ π * C / (2 * Real.log 2) * (φ / η) + ε := by
  have hk := kap'_lim hG
  constructor
  · have h := asym_aux' (a := fun _ => 1) (a0 := 1)
      (X := fun n => ∫ x in Set.Icc (-φ) φ, (kap (Ω n) - F (Ω n) (c n) x))
      tendsto_const_nhds one_pos hk hφ hε hC (by
        filter_upwards [eventually_ge_atTop 1] with n hn y hy
        rw [one_mul]
        exact (mean_bound hn (hG.ne n) (hG.pos n) (hG.dom n) (hc n) hy).2)
    rwa [div_one] at h
  · intro η hη hη'
    have hl : Tendsto (fun n : ℕ => η - 1 / (4 * (n : ℝ) ^ 2) - Real.logb 2 (W n) / (n : ℝ) ^ 2) atTop
        (𝓝 η) := by
      have := (inv_sq_lim.const_sub η).sub hG.lim
      rwa [sub_zero, sub_zero] at this
    exact asym_aux' (X := fun n => volume.real (Bad (Ω n) (c n) φ η)) hl hη hk hφ hε hC (by
      filter_upwards [eventually_ge_atTop 1] with n hn y hy
      exact bad_bound hn (hG.ne n) (hG.pos n) (hG.dom n) (hc n) hy hη')

/-- **Corollary.** Classes `𝓕 n` of `2 ^ o(n²)` orders do not dominate the sum: outside the same small set of
couplings their part of the sum is at most `2 ^ (-(1/4 - η) n² + δ n²) |Z(b)|`, for every `δ > 0` and large `n`. -/
theorem small_classes {Ω 𝓕 : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W)
    (h𝓕 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ((𝓕 n).card : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ) ^ 2))
    {c : ℕ → ℕ → ℝ} (hc : ∀ n, 0 ≤ c n 0) {C : ℝ}
    (hC : ∀ C' > C, ∀ᶠ n in atTop, Cn (Ω n) (c n) ≤ C') {φ ε η δ : ℝ} (hφ : 0 < φ) (hε : 0 < ε)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Set ℝ, MeasurableSet B ∧
      volume.real B / (2 * φ) ≤ π * C / (2 * Real.log 2) * (φ / η) + ε ∧
      ∀ b ∈ Set.Icc (-φ) φ \ B,
        (2 : ℝ) ^ ((1 / 4 - η) * (n : ℝ) ^ 2) ≤ ‖Z (Ω n) (c n) b‖ ∧
        ‖Z (𝓕 n) (c n) b‖ ≤
          (2 : ℝ) ^ (-((1 / 4 - η) * (n : ℝ) ^ 2) + δ * (n : ℝ) ^ 2) * ‖Z (Ω n) (c n) b‖ := by
  filter_upwards [(weak_coupling hG hc hC hφ hε).2 η hη hη', h𝓕 δ hδ] with n h3 h4
  refine ⟨Bad (Ω n) (c n) φ η, meas_Bad _ _ _ _, h3, fun b hb => ?_⟩
  have h5 : (2 : ℝ) ^ ((1 / 4 - η) * (n : ℝ) ^ 2) ≤ ‖Z (Ω n) (c n) b‖ :=
    not_lt.1 fun h => hb.2 ⟨hb.1, h⟩
  refine ⟨h5, (norm_Z_le _ _ _).trans (h4.trans ?_)⟩
  calc (2 : ℝ) ^ (δ * (n : ℝ) ^ 2) =
        (2 : ℝ) ^ (-((1 / 4 - η) * (n : ℝ) ^ 2) + δ * (n : ℝ) ^ 2) *
          (2 : ℝ) ^ ((1 / 4 - η) * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end

end QGCLow
#print axioms QGCLow.mean_all_n
#print axioms QGCLow.weak_coupling
#print axioms QGCLow.small_classes
