import Threshold.Bessel

/-! The unit increments of the face averages are first-order coefficients on the cube. -/
noncomputable section
open scoped BigOperators
namespace Threshold

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Swap the coordinate with a fresh, independent uniform digit. -/
private theorem resample (j : Fin n) (h : Cube n → H) :
    (𝔼 e : Cube n, 𝔼 a : Fin 3, h (Function.update e j a)) = 𝔼 e, h e := by
  let σ : Cube n × Fin 3 → Cube n × Fin 3 :=
    fun z => (Function.update z.1 j z.2, z.1 j)
  have hσ : Function.Involutive σ := by
    rintro ⟨e, a⟩
    simp [σ]
  calc
    _ = 𝔼 z : Cube n × Fin 3, h (Function.update z.1 j z.2) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 z : Cube n × Fin 3, h z.1 :=
      Fintype.expect_bijective σ hσ.bijective
        (fun z => h (Function.update z.1 j z.2)) (fun z => h z.1) (fun _ => rfl)
    _ = 𝔼 e, h e := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]

/-- With the center subtracted, the two nonzero weights still give the face difference. -/
private theorem face_diff (F : Tor n m → H) (j : Fin n) (x : Tor n m) :
    face F j (x + axis m j) - face F j x =
      (3 : ℝ) • 𝔼 e : Cube n, chi j e • (F (x + step m e) - F x) := by
  unfold face
  rw [← Finset.expect_sub_distrib,
    ← resample j (fun e => chi j e • (F (x + step m e) - F x)), Finset.smul_expect]
  refine Finset.expect_congr rfl ?_
  intro e _
  have hs : x + axis m j + step m (Function.update e j 0) =
      x + step m (Function.update e j 1) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [axis, step]
    · simp [axis, step, hi]
  rw [hs, show (3 : ℝ) = (Fintype.card (Fin 3) : ℝ) by simp,
    Nat.cast_smul_eq_nsmul, Fintype.card_smul_expect, Fin.sum_univ_three]
  have h0 : chi j (Function.update e j 0) = -1 := by simp [chi]
  have h1 : chi j (Function.update e j 1) = 1 := by simp [chi]
  have h2 : chi j (Function.update e j 2) = 0 := by
    simp [chi, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  rw [h0, h1, h2, neg_one_smul, one_smul, zero_smul, add_zero]
  abel

variable {X : Type*} [MetricSpace X] {p : X → H} {D t : ℝ}

/-- The sum of the squared face increments is controlled by local metric energy. -/
theorem smooth (hp : AtScale D t p) (f : Tor n m → X) (x : Tor n m) :
    (∑ j : Fin n, cost (face (p ∘ f) j) j x) ≤
      6 * 𝔼 e : Cube n, dist (f (x + step m e)) (f x) ^ 2 := by
  let g : Cube n → H := fun e => p (f (x + step m e)) - p (f x)
  have hg : (𝔼 e, ‖g e‖ ^ 2) ≤ 𝔼 e : Cube n, dist (f (x + step m e)) (f x) ^ 2 := by
    refine Finset.expect_le_expect ?_
    intro e _
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [g, dist_eq_norm] using hp.1 (f (x + step m e)) (f x)
  calc
    _ = 9 * ∑ j : Fin n, ‖𝔼 e, chi j e • g e‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [cost, dist_eq_norm, face_diff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_pow]
      rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
      rfl
    _ ≤ 9 * ((2 / 3 : ℝ) * 𝔼 e, ‖g e‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (bessel g) (by norm_num)
    _ = 6 * 𝔼 e, ‖g e‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by norm_num)

end Threshold
