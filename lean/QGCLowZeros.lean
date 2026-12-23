import QGCLowMain
import Mathlib.MeasureTheory.Topology

/-! # The zeros of `Z` on the real line have measure zero

So the convention `log 0 = 0` of Lean in `F` does not change the integrals: with `log 0 = -∞` they are the same. -/

namespace QGCLow
open Finset QGCF MeasureTheory
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem zeros_null {Ω : Finset (Rel n)} (hΩ : Ω.Nonempty) (c : ℕ → ℝ) :
    volume {b : ℝ | Z Ω c b = 0} = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun z => ∑ r ∈ Ω, Complex.exp (Complex.I * z * S c r) := ⟨_, rfl⟩
  have hfd : Differentiable ℂ f := by rw [hf]; fun_prop
  have han : AnalyticOnNhd ℝ (Z Ω c) Set.univ := by
    intro x _
    have h1 : AnalyticAt ℝ f ((Complex.ofRealCLM x : ℂ)) := (hfd.analyticAt _).restrictScalars
    have h2 := h1.comp (Complex.ofRealCLM.analyticAt x)
    have h3 : Z Ω c = f ∘ Complex.ofRealCLM := by rw [hf]; rfl
    rw [h3]; exact h2
  have h0 : Z Ω c 0 ≠ 0 := by
    have : Z Ω c 0 = (Ω.card : ℂ) := by simp [Z]
    rw [this]; exact_mod_cast (card_pos.2 hΩ).ne'
  have h1 := han.preimage_zero_mem_codiscrete h0
  have h2 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ h1
  rw [Measure.restrict_univ, mem_ae_iff] at h2
  convert h2 using 2
  ext b; simp

end

end QGCLow
#print axioms QGCLow.zeros_null
