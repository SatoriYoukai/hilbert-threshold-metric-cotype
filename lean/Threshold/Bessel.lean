import Threshold.Basic

/-! Orthogonality of the signed coordinates of the ternary cube. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace Threshold

variable {n : ℕ}

-- Swapping a fresh uniform letter with coordinate j preserves the product average.
private lemma average_coordinate (j : Fin n) (f : Cube n → ℝ) :
    (𝔼 e, f e) = 𝔼 e : Cube n, (f (Function.update e j 0) +
      f (Function.update e j 1) + f (Function.update e j 2)) / 3 := by
  let sw : Cube n × Fin 3 → Cube n × Fin 3 :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hs : Function.Involutive sw := by
    rintro ⟨e, a⟩
    simp [sw]
  have h := Fintype.expect_bijective sw hs.bijective
    (fun p => f (Function.update p.1 j p.2)) (fun p => f p.1) (fun _ => rfl)
  have avg (u : Fin 3 → ℝ) : (𝔼 a, u a) = (u 0 + u 1 + u 2) / 3 := by
    norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three]
  simp only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] at h
  simpa only [avg] using h.symm

theorem chi_zero (j : Fin n) : (𝔼 e, chi j e) = 0 := by
  rw [average_coordinate j]
  apply Finset.expect_eq_zero
  intro e _
  norm_num [chi, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma chi_covariance (i j : Fin n) :
    (𝔼 e, chi i e * chi j e) = if i = j then (2 / 3 : ℝ) else 0 := by
  rw [average_coordinate i,
    ← Fintype.expect_const (ι := Cube n) (if i = j then (2 / 3 : ℝ) else 0)]
  apply Finset.expect_congr rfl
  intro e _
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  obtain rfl | h := eq_or_ne i j
  · norm_num [chi, h20, h21]
  · norm_num [chi, h, h20, h21, Function.update_of_ne h.symm]
    split_ifs <;> norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_average (x : H) (f : Cube n → H) :
    ⟪x, 𝔼 e, f e⟫_ℝ = 𝔼 e, ⟪x, f e⟫_ℝ := by
  change (innerₗ H x) (𝔼 e, f e) = 𝔼 e, (innerₗ H x) (f e)
  rw [Finset.expect, Finset.expect, map_nnrat_smul, map_sum]

private lemma synthesis_norm (v : Fin n → H) :
    (𝔼 e, ‖∑ i, chi i e • v i‖ ^ 2) = (2 / 3 : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, (𝔼 e, chi i e * chi j e) * ⟪v i, v j⟫_ℝ := by
      simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, Finset.expect_sum_comm,
        Finset.expect_mul, mul_assoc]
    _ = _ := by
      simp [chi_covariance, ite_mul, Finset.mul_sum]

/-- Bessel's inequality for the unnormalised ternary coordinate functions. -/
theorem bessel (g : Cube n → H) :
    (∑ j : Fin n, ‖𝔼 e, chi j e • g e‖ ^ 2) ≤ (2 / 3 : ℝ) * 𝔼 e, ‖g e‖ ^ 2 := by
  let v : Fin n → H := fun j => 𝔼 e, chi j e • g e
  let a : Cube n → H := fun e => ∑ j, chi j e • v j
  have hc : (𝔼 e, ⟪a e, g e⟫_ℝ) = ∑ j, ‖v j‖ ^ 2 := by
    simp only [a, sum_inner, Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← real_inner_self_eq_norm_sq]
    change (𝔼 e, ⟪chi j e • v j, g e⟫_ℝ) = ⟪v j, 𝔼 e, chi j e • g e⟫_ℝ
    simp only [inner_average, real_inner_smul_left, real_inner_smul_right]
  have ha : (𝔼 e, ‖a e‖ ^ 2) = (2 / 3 : ℝ) * ∑ j, ‖v j‖ ^ 2 := synthesis_norm v
  have hn : 0 ≤ 𝔼 e, ‖a e - (2 / 3 : ℝ) • g e‖ ^ 2 :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, ha, hc] at hn
  change (∑ j, ‖v j‖ ^ 2) ≤ (2 / 3 : ℝ) * 𝔼 e, ‖g e‖ ^ 2
  linarith only [hn]

end Threshold
