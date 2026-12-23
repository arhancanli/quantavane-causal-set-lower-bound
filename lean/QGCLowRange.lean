import QGCLowAsym
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The constant `C` for actions of finite range; the link action, `d = 2`, `d = 4` -/

namespace QGCLow
open Finset QGCF MeasureTheory Filter
open scoped Classical Real Topology
noncomputable section

variable {n : ℕ}

/-- Related pairs with fewer than `K` elements between them. -/
def near (K : ℕ) (r : Rel n) : Rel n := r.filter fun p => (btw r p.1 p.2).card < K
/-- Their graph. -/
def nearGraph (K : ℕ) (r : Rel n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b => (a, b) ∈ near K r

/-- A triangle of the graph is a chain, so there are at most `K n²` of them. -/
theorem near_tri (K : ℕ) {r : Rel n} (hr : IsOrd r) :
    ((nearGraph K r).cliqueSet 3).ncard ≤ K * n ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Finset (Fin n)), T = (near K r).biUnion fun p =>
    (btw r p.1 p.2).image fun y => {p.1, y, p.2} := ⟨_, rfl⟩
  have key : ∀ x y z, (x, y) ∈ near K r → (y, z) ∈ near K r → ((x, z) ∈ near K r ∨ (z, x) ∈ near K r) →
      ({x, y, z} : Finset (Fin n)) ∈ T := by
    intro x y z h1 h2 h3
    have a1 := (mem_filter.1 h1).1
    have a2 := (mem_filter.1 h2).1
    rcases h3 with h3 | h3
    · rw [hT]
      exact mem_biUnion.2 ⟨(x, z), h3, mem_image.2 ⟨y, mem_btw.2 ⟨a1, a2⟩, rfl⟩⟩
    · exact absurd (hr.2 _ _ _ (hr.2 _ _ _ a1 a2) (mem_filter.1 h3).1) (hr.1 x)
  have hsub : (nearGraph K r).cliqueSet 3 ⊆ (T : Set (Finset (Fin n))) := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
    simp only [nearGraph, SimpleGraph.fromRel_adj] at hab hac hbc
    have p1 : ({a, b, c} : Finset (Fin n)) = {a, c, b} := by
      ext t; simp only [mem_insert, mem_singleton]; tauto
    have p2 : ({a, b, c} : Finset (Fin n)) = {c, a, b} := by
      ext t; simp only [mem_insert, mem_singleton]; tauto
    have p3 : ({a, b, c} : Finset (Fin n)) = {b, a, c} := by
      ext t; simp only [mem_insert, mem_singleton]; tauto
    have p4 : ({a, b, c} : Finset (Fin n)) = {b, c, a} := by
      ext t; simp only [mem_insert, mem_singleton]; tauto
    have p5 : ({a, b, c} : Finset (Fin n)) = {c, b, a} := by
      ext t; simp only [mem_insert, mem_singleton]; tauto
    rw [mem_coe]
    rcases hab.2 with h1 | h1 <;> rcases hac.2 with h2 | h2 <;> rcases hbc.2 with h3 | h3
    · exact key a b c h1 h3 (Or.inl h2)
    · rw [p1]; exact key a c b h2 h3 (Or.inl h1)
    · exact key a b c h1 h3 (Or.inr h2)
    · rw [p2]; exact key c a b h2 h1 (Or.inl h3)
    · rw [p3]; exact key b a c h1 h2 (Or.inl h3)
    · rw [p3]; exact key b a c h1 h2 (Or.inr h3)
    · rw [p4]; exact key b c a h3 h2 (Or.inl h1)
    · rw [p5]; exact key c b a h3 h1 (Or.inl h2)
  have h1 := Set.ncard_le_ncard hsub (finite_toSet T)
  rw [Set.ncard_coe_finset] at h1
  refine h1.trans ?_
  rw [hT]
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ K fun p hp =>
    card_image_le.trans (mem_filter.1 hp).2.le).trans ?_)
  rw [smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left K ((card_le_univ _).trans (le_of_eq ?_))
  rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- `∑_{j < K} N_j ≤ n²/4 + 27 K n`. -/
theorem near_card (hn : 1 ≤ n) (K : ℕ) {r : Rel n} (hr : IsOrd r) :
    ((near K r).card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 27 * K * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨σ, hσ⟩ := exists_linExt hr
  have h1 : near K r ⊆ dirE σ (nearGraph K r) := by
    rintro ⟨a, b⟩ hab
    have h1 := (mem_filter.1 hab).1
    refine mem_dirE.2 ⟨?_, hσ a b h1⟩
    rw [nearGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl hab⟩
    rw [h] at h1; exact hr.1 _ h1
  have h2 : ((near K r).card : ℝ) ≤ ((dirE σ (nearGraph K r)).card : ℝ) := by
    exact_mod_cast card_le_card h1
  have h3 : (((nearGraph K r).cliqueSet 3).ncard : ℝ) ≤ K * (n : ℝ) ^ 2 := by
    exact_mod_cast near_tri K hr
  have h4 : 27 * (((nearGraph K r).cliqueSet 3).ncard : ℝ) / n ≤ 27 * K * n := by
    rw [div_le_iff₀ hn']; nlinarith
  linarith [dirE_le hn σ (nearGraph K r)]

/-- The action as a sum over the related pairs. -/
theorem S_eq (c : ℕ → ℝ) {r : Rel n} (hr : IsOrd r) :
    S c r = ∑ p ∈ r, c (btw r p.1 p.2).card := by
  have h : ∀ p ∈ r, (btw r p.1 p.2).card ∈ range n := by
    intro p _
    rw [mem_range]
    have h1 : btw r p.1 p.2 ⊂ univ := by
      refine (ssubset_univ_iff).2 fun h => ?_
      have h2 : p.1 ∈ btw r p.1 p.2 := by rw [h]; exact mem_univ _
      exact hr.1 _ (mem_btw.1 h2).1
    have h3 := card_lt_card h1
    rwa [card_univ, Fintype.card_fin] at h3
  rw [← sum_fiberwise_of_maps_to h]
  unfold S Nj
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => c j) fun p hp => by rw [(mem_filter.1 hp).2], sum_const,
    nsmul_eq_mul, mul_comm]

theorem S_le {K : ℕ} {c : ℕ → ℝ} {L : ℝ} (hz : ∀ j ≥ K, c j = 0) (hL : ∀ j, c j ≤ L) {r : Rel n}
    (hr : IsOrd r) : S c r ≤ L * ((near K r).card : ℝ) := by
  rw [S_eq c hr, ← sum_filter_add_sum_filter_not r (fun p => (btw r p.1 p.2).card < K)]
  have h1 : ∑ p ∈ r.filter (fun p => ¬(btw r p.1 p.2).card < K), c (btw r p.1 p.2).card = 0 :=
    sum_eq_zero fun p hp => hz _ (not_lt.1 (mem_filter.1 hp).2)
  rw [h1, add_zero]
  refine (sum_le_card_nsmul _ _ L fun p _ => hL _).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, mul_comm]; rfl

/-- **Proposition (ii)** for actions of finite range: `lim sup C_n ≤ c₀/8 + (1/4) min {M, L - c₀}` if
`-M ≤ c_j ≤ L` for all `j` and `c_j = 0` for `j ≥ K`. -/
theorem Cn_range {K : ℕ} {c : ℕ → ℝ} (hz : ∀ j ≥ K, c j = 0) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hcM : ∀ j, -M ≤ c j) (hcL : ∀ j, c j ≤ L) (hc0 : 0 ≤ c 0)
    {Ω : ∀ n, Finset (Rel n)} (hne : ∀ n, (Ω n).Nonempty)
    (h2 : ∀ n, Ω n ⊆ orders n) :
    ∀ C' > c 0 / 8 + min M (L - c 0) / 4, ∀ᶠ n in atTop, Cn (Ω n) c ≤ C' := by
  intro C' hC'
  have t1 : Tendsto (fun n : ℕ => c 0 / 8 + (M / 4 + 27 * K * M / (n : ℝ))) atTop
      (𝓝 (c 0 / 8 + (M / 4 + 0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).const_add _).const_add _
  have t2 : Tendsto (fun n : ℕ => c 0 / 8 + ((L - c 0) / 4 + 27 * K * L / (n : ℝ) +
      c 0 * (1 / (4 * (n : ℝ) ^ 2)))) atTop (𝓝 (c 0 / 8 + ((L - c 0) / 4 + 0 + c 0 * 0))) :=
    (((tendsto_const_div_atTop_nhds_zero_nat _).const_add _).add (inv_sq_lim.const_mul _)).const_add _
  rcases min_choice M (L - c 0) with h | h
  · rw [h] at hC'
    filter_upwards [t1.eventually_lt_const (show c 0 / 8 + (M / 4 + 0) < C' by linarith), eventually_ge_atTop 1] with n h3 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_trans ?_ h3.le
    unfold Cn En
    have h4 : sSup ((fun r => -S c r) '' (Ω n : Set (Rel n))) ≤ M * ((n : ℝ) ^ 2 / 4 + 27 * K * n) := by
      refine csSup_le ((coe_nonempty.2 (hne n)).image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hr' := mem_orders.1 (h2 n (mem_coe.1 hr))
      have h5 := S_le (K := K) (c := fun j => -c j) (L := M) (fun j hj => by simp [hz j hj])
        (fun j => by linarith [hcM j]) hr'
      rw [S_neg] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left (near_card hn K hr') hM)
    have h5 : M / 4 + 27 * K * M / (n : ℝ) = M * ((n : ℝ) ^ 2 / 4 + 27 * K * n) / (n : ℝ) ^ 2 := by
      field_simp
    rw [h5]
    have := (min_le_left _ (sSup ((fun r => S c r) '' (Ω n : Set (Rel n))) -
      c 0 * ((n ^ 2 / 4 : ℕ) : ℝ))).trans h4
    gcongr
  · rw [h] at hC'
    filter_upwards [t2.eventually_lt_const
      (show c 0 / 8 + ((L - c 0) / 4 + 0 + c 0 * 0) < C' by linarith), eventually_ge_atTop 1] with n h3 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_trans ?_ h3.le
    unfold Cn En
    have h4 : sSup ((fun r => S c r) '' (Ω n : Set (Rel n))) ≤ L * ((n : ℝ) ^ 2 / 4 + 27 * K * n) := by
      refine csSup_le ((coe_nonempty.2 (hne n)).image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hr' := mem_orders.1 (h2 n (mem_coe.1 hr))
      exact (S_le hz hcL hr').trans (mul_le_mul_of_nonneg_left (near_card hn K hr') hL)
    have h5 : (L - c 0) / 4 + 27 * K * L / (n : ℝ) + c 0 * (1 / (4 * (n : ℝ) ^ 2)) =
        (L * ((n : ℝ) ^ 2 / 4 + 27 * K * n) - c 0 * ((n : ℝ) ^ 2 / 4 - 1 / 4)) / (n : ℝ) ^ 2 := by
      field_simp; try ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left (N_ge n) hc0
    have := (min_le_right (sSup ((fun r => -S c r) '' (Ω n : Set (Rel n)))) _).trans
      (sub_le_sub h4 h6)
    gcongr

/-- The coefficients of the link action, of `d = 2` and of `d = 4` (Benincasa--Dowker). -/
def cLink : ℕ → ℝ | 0 => 1 | _ => 0
def cTwo : ℕ → ℝ | 0 => 1 | 1 => -2 | 2 => 1 | _ => 0
def cFour : ℕ → ℝ | 0 => 1 | 1 => -9 | 2 => 16 | 3 => -8 | _ => 0

/-- A bound with a rounded constant absorbs the `o(1)`. -/
theorem bad_of_C {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W) {c : ℕ → ℝ} (hc : 0 ≤ c 0) {C q : ℝ}
    (hC : ∀ C' > C, ∀ᶠ n in atTop, Cn (Ω n) c ≤ C') (hq : π * C / (2 * Real.log 2) < q)
    {φ η : ℝ} (hφ : 0 < φ) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∀ᶠ n in atTop, volume.real (Bad (Ω n) c φ η) ≤ q * (φ / η) * (2 * φ) := by
  have h0 : 0 < φ / η := by positivity
  have h := (weak_coupling hG (c := fun _ => c) (fun _ => hc) hC hφ
    (mul_pos (sub_pos.2 hq) h0)).2 η hη hη'
  filter_upwards [h] with n hn
  rw [div_le_iff₀ (by positivity)] at hn
  refine hn.trans (le_of_eq ?_)
  ring

theorem const_link : π * (1 / 8) / (2 * Real.log 2) < 0.284 := by
  have h1 := Real.pi_lt_d4
  have h2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by positivity)]; linarith

theorem const_four : π * (19 / 8) / (2 * Real.log 2) < 5.39 := by
  have h1 := Real.pi_lt_d4
  have h2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by positivity)]; linarith

/-- `C = 1/8` for the link action. -/
theorem C_link {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W) :
    ∀ C' > (1 / 8 : ℝ), ∀ᶠ n in atTop, Cn (Ω n) cLink ≤ C' := by
  have h := Cn_range (K := 1) (c := cLink) (M := 0) (L := 1)
    (fun j hj => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; rw [add_comm]; rfl) le_rfl zero_le_one
    (fun j => by rcases j with _ | j <;> simp [cLink]) (fun j => by rcases j with _ | j <;> simp [cLink])
    (by simp [cLink]) hG.ne hG.sub
  simpa [cLink] using h

theorem S_link (hn : 1 ≤ n) (r : Rel n) : S cLink r = (Nj r 0 : ℝ) := by
  unfold S
  rw [sum_eq_single 0]
  · simp [cLink]
  · intro j _ hj; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp [cLink]
  · intro h; exact absurd (mem_range.2 hn) h

/-- **The link action** `S = N_0` on all labelled partial orders. For `φ > 0`, `0 < η ≤ 1/4` and all large `n` the
couplings `b ∈ [-φ, φ]` with `|∑_P exp (i b N_0(P))| < 2 ^ ((1/4 - η) n²)` have relative measure `≤ 0.284 φ/η`. -/
theorem link_action {φ η : ℝ} (hφ : 0 < φ) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop, volume.real {b : ℝ | b ∈ Set.Icc (-φ) φ ∧
      ‖∑ r ∈ orders n, Complex.exp (Complex.I * b * (Nj r 0 : ℝ))‖ <
        (2 : ℝ) ^ ((1 / 4 - η) * (n : ℝ) ^ 2)} ≤ 0.284 * (φ / η) * (2 * φ) := by
  filter_upwards [bad_of_C good_orders (c := cLink) (by simp [cLink]) (C_link good_orders) const_link hφ hη hη',
    eventually_ge_atTop 1] with n h hn
  simpa only [Bad, Z, S_link hn] using h

/-- **`d = 2`**, `(c_j) = (1, -2, 1)`: the same constant. -/
theorem two_dim {φ η : ℝ} (hφ : 0 < φ) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∀ᶠ n in atTop, volume.real (Bad (orders n) cTwo φ η) ≤ 0.284 * (φ / η) * (2 * φ) := by
  refine bad_of_C good_orders (by simp [cTwo]) ?_ const_link hφ hη hη'
  have h := Cn_range (K := 3) (c := cTwo) (M := 2) (L := 1)
    (fun j hj => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; rw [add_comm]; rfl) zero_le_two zero_le_one
    (fun j => by rcases j with _ | _ | _ | j <;> norm_num [cTwo])
    (fun j => by rcases j with _ | _ | _ | j <;> norm_num [cTwo])
    (by simp [cTwo]) good_orders.ne good_orders.sub
  have e : cTwo 0 / 8 + min 2 (1 - cTwo 0) / 4 = 1 / 8 := by norm_num [cTwo]
  rw [e] at h; exact h

/-- **`d = 4`**, `(c_j) = (1, -9, 16, -8)`: `C ≤ 19/8`. -/
theorem four_dim {φ η : ℝ} (hφ : 0 < φ) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∀ᶠ n in atTop, volume.real (Bad (orders n) cFour φ η) ≤ 5.39 * (φ / η) * (2 * φ) := by
  refine bad_of_C good_orders (by simp [cFour]) ?_ const_four hφ hη hη'
  have h := Cn_range (K := 4) (c := cFour) (M := 9) (L := 16)
    (fun j hj => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; rw [add_comm]; rfl) (by norm_num) (by norm_num)
    (fun j => by rcases j with _ | _ | _ | _ | j <;> norm_num [cFour])
    (fun j => by rcases j with _ | _ | _ | _ | j <;> norm_num [cFour])
    (by simp [cFour]) good_orders.ne good_orders.sub
  have e : cFour 0 / 8 + min 9 (16 - cFour 0) / 4 = 19 / 8 := by norm_num [cFour]
  rw [e] at h; exact h

end

end QGCLow
#print axioms QGCLow.Cn_range
#print axioms QGCLow.link_action
#print axioms QGCLow.two_dim
#print axioms QGCLow.four_dim
