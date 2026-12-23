import QGCLowCount

/-! # Theorem 1 (c): the upper limit for fixed `b` -/

namespace QGCLow
open Finset QGCF MeasureTheory Filter
open scoped Classical Real Topology ENNReal
noncomputable section

/-- The upper limit of `F_n(b)`. -/
def Fsup (Ω : ∀ n, Finset (Rel n)) (c : ℕ → ℕ → ℝ) (x : ℝ) : ℝ :=
  limsup (fun n => F (Ω n) (c n) x) atTop

theorem point_c {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W)
    (c : ℕ → ℕ → ℝ) (x : ℝ) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    q * ENNReal.ofReal (1 / 4 - Fsup Ω c x) ≤
      liminf (fun n => q * ENNReal.ofReal (kap (Ω n) - F (Ω n) (c n) x)) atTop := by
  have hk := kap_lim hG
  have hb : IsBoundedUnder (· ≤ ·) atTop fun n => F (Ω n) (c n) x := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [hk.eventually_lt_const (by norm_num : (1 / 4 : ℝ) < 1)] with n hn
    have := gap_nonneg (hG.ne n) (c n) x
    linarith
  have ht : Tendsto (fun e : ℝ => q * ENNReal.ofReal (1 / 4 - Fsup Ω c x - 2 * e)) (𝓝[>] 0)
      (𝓝 (q * ENNReal.ofReal (1 / 4 - Fsup Ω c x))) := by
    have h : Continuous fun e : ℝ => 1 / 4 - Fsup Ω c x - 2 * e := by fun_prop
    have h3 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [mul_zero, sub_zero] at h3
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h3) (Or.inr hq)
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  have h3 : ∀ᶠ n in atTop, F (Ω n) (c n) x < Fsup Ω c x + e :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he') hb
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h3, hk.eventually_const_lt (by linarith : 1 / 4 - e < 1 / 4)] with n h4 h5
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Theorem 1 (c).** `∫ (1/4 - lim sup F_n(b)) db / b² ≤ π C / ln 2`. So for almost every `b` near `0` the upper
limit of `log₂ |Z_n(b)| / n²` is close to `1/4` in this mean. -/
theorem part_c {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W)
    {c : ℕ → ℕ → ℝ} (hc : ∀ n, 0 ≤ c n 0) {C : ℝ}
    (hC : ∀ C' > C, ∀ᶠ n in atTop, Cn (Ω n) (c n) ≤ C') :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 / 4 - Fsup Ω c x) / x ^ 2) ≤ ENNReal.ofReal (π * C / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi := Real.pi_pos
  have hFm : Measurable (Fsup Ω c) := by
    unfold Fsup; exact Measurable.limsup fun n => meas_F (Ω n) (c n)
  -- for fixed `y > 0`: Fatou in `n`
  have hy1 : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ENNReal.ofReal (1 / (x ^ 2 + y ^ 2)) *
      ENNReal.ofReal (1 / 4 - Fsup Ω c x) ≤ ENNReal.ofReal (π * C / Real.log 2) := by
    intro y hy
    have hstep : ∀ C' > C, ∫⁻ x : ℝ, ENNReal.ofReal (1 / (x ^ 2 + y ^ 2)) *
        ENNReal.ofReal (1 / 4 - Fsup Ω c x) ≤ ENNReal.ofReal (π * C' / Real.log 2) := by
      intro C' hC'
      have hm : ∀ n, Measurable fun x : ℝ => ENNReal.ofReal (1 / (x ^ 2 + y ^ 2)) *
          ENNReal.ofReal (kap (Ω n) - F (Ω n) (c n) x) := fun n =>
        (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (1 / (x ^ 2 + y ^ 2))).mul
          (measurable_const.sub (meas_F (Ω n) (c n))).ennreal_ofReal
      have hR : Tendsto (fun n => ENNReal.ofReal (π * (kap' (Ω n) + Real.logb 2 (W n) / (n : ℝ) ^ 2 + C' * y / Real.log 2) / y)) atTop
          (𝓝 (ENNReal.ofReal (π * C' / Real.log 2))) := by
        have h := (((kap'_lim hG).add_const (C' * y / Real.log 2)).const_mul π).div_const y
        have e : π * (0 + C' * y / Real.log 2) / y = π * C' / Real.log 2 := by
          rw [zero_add]; field_simp
        rw [e] at h
        exact ENNReal.tendsto_ofReal h
      refine (lintegral_mono fun x => point_c hG c x ENNReal.ofReal_ne_top).trans
        ((lintegral_liminf_le hm).trans ?_)
      rw [← hR.liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards [hC C' hC', eventually_ge_atTop 1] with n h3 hn
      obtain ⟨h4, h5⟩ := main_ineq_w hn (hG.ne n) (hG.pos n) (hG.dom n) (hc n) hy
      have hg := gap_nonneg (hG.ne n) (c n)
      have e1 : (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (kap (Ω n) - F (Ω n) (c n) x)) = fun x : ℝ =>
          y * (1 / (x ^ 2 + y ^ 2) * (kap (Ω n) - F (Ω n) (c n) x)) := by funext x; ring
      have h6 : Integrable fun x : ℝ => 1 / (x ^ 2 + y ^ 2) * (kap (Ω n) - F (Ω n) (c n) x) := by
        rw [e1] at h4
        have := h4.const_mul y⁻¹
        simpa only [inv_mul_cancel_left₀ hy.ne'] using this
      have e2 : ∫⁻ x : ℝ, ENNReal.ofReal (1 / (x ^ 2 + y ^ 2)) *
          ENNReal.ofReal (kap (Ω n) - F (Ω n) (c n) x) =
          ENNReal.ofReal (∫ x : ℝ, 1 / (x ^ 2 + y ^ 2) * (kap (Ω n) - F (Ω n) (c n) x)) := by
        rw [ofReal_integral_eq_lintegral_ofReal h6
          (Eventually.of_forall fun x => mul_nonneg (by positivity) (hg x))]
        exact lintegral_congr fun x => (ENNReal.ofReal_mul (by positivity)).symm
      rw [e2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [e1, integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ hpi, one_mul] at h5
      rw [le_div_iff₀ hy, mul_comm]
      refine h5.trans ?_
      rw [mul_comm]
      gcongr
    have ht : Tendsto (fun C' : ℝ => ENNReal.ofReal (π * C' / Real.log 2)) (𝓝[>] C)
        (𝓝 (ENNReal.ofReal (π * C / Real.log 2))) := by
      have h : Continuous fun C' : ℝ => π * C' / Real.log 2 := Continuous.div_const (by fun_prop) _
      exact ENNReal.tendsto_ofReal ((h.tendsto C).mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with C' h; exact hstep C' h)
  -- `y → 0`: Fatou again
  have hm2 : ∀ k : ℕ, Measurable fun x : ℝ => ENNReal.ofReal (1 / (x ^ 2 + sk k ^ 2)) *
      ENNReal.ofReal (1 / 4 - Fsup Ω c x) := fun k =>
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (1 / (x ^ 2 + sk k ^ 2))).mul
      (measurable_const.sub hFm).ennreal_ofReal
  have hlc : liminf (fun _ : ℕ => ENNReal.ofReal (π * C / Real.log 2)) atTop =
      ENNReal.ofReal (π * C / Real.log 2) := liminf_const _
  refine le_trans (lintegral_mono fun x => ?_) ((lintegral_liminf_le hm2).trans
    ((liminf_le_liminf (Eventually.of_forall fun k => hy1 (sk k) (sk_pos k))).trans hlc.le))
  by_cases hx : x = 0
  · rw [hx]; simp
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have h3 : Tendsto (fun k => 1 / (x ^ 2 + sk k ^ 2)) atTop (𝓝 (1 / (x ^ 2 + 0 ^ 2))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div ((sk_lim.pow 2).const_add (x ^ 2)) (by simpa using hx)
    rw [zero_pow two_ne_zero, add_zero] at h3
    have h4 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (1 / 4 - Fsup Ω c x))
      (ENNReal.tendsto_ofReal h3) (Or.inr ENNReal.ofReal_ne_top)
    show ENNReal.ofReal ((1 / 4 - Fsup Ω c x) / x ^ 2) ≤ _
    have e : (1 / 4 - Fsup Ω c x) / x ^ 2 = 1 / x ^ 2 * (1 / 4 - Fsup Ω c x) := by ring
    rw [e, ENNReal.ofReal_mul (by positivity)]
    exact h4.liminf_eq.ge

end

end QGCLow
#print axioms QGCLow.part_c
