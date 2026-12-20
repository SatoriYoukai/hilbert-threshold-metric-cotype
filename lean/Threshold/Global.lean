import Threshold.Axis
import Threshold.Smooth

/-! A single threshold for the whole torus, followed by summation over the axes. -/
noncomputable section
open scoped BigOperators
namespace Threshold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MetricSpace X] {D : ℝ}

/-- An upper bound proved with every strictly larger energy also works at energy zero. -/
private lemma global_close {L C S : ℝ} (hC : 0 < C)
    (h : ∀ A : ℝ, S < A → L ≤ C * A) : L ≤ C * S := by
  apply (div_le_iff₀' hC).mp
  by_contra! hlt
  obtain ⟨A, hSA, hA⟩ := exists_between hlt
  exact (not_le.mpr hA) ((div_le_iff₀' hC).mpr (h A hSA))

/-- The box side was chosen so that even the worst translate has few bad paths. -/
private lemma global_small (n : ℕ) {N m r q S A U : ℝ}
    (_hN : 0 ≤ N) (hU : 0 ≤ U) (hq : 0 ≤ q) (hS : 0 ≤ S) (hSA : S ≤ A)
    (hr : 0 < r) (hlarge : 32 * D ^ 2 * U * q ^ (n + 1) ≤ r)
    (hNm : N + 1 ≤ m) (hm : m = q * r) :
    (m / r) ^ n * (16 * D ^ 2 * (N + 1) * (U * S)) ≤ (r * Real.sqrt A) ^ 2 / 2 := by
  have hA := hS.trans hSA
  have hdiv : m / r = q := by rw [hm, mul_div_cancel_right₀ _ hr.ne']
  rw [hdiv, mul_pow r, Real.sq_sqrt hA]
  calc
    _ ≤ q ^ n * (16 * D ^ 2 * m * (U * A)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hNm (by positivity))
        (mul_le_mul_of_nonneg_left hSA hU) (by positivity) (by rw [hm]; positivity)
    _ = (32 * D ^ 2 * U * q ^ (n + 1)) * (r * A / 2) := by rw [hm, pow_succ]; ring
    _ ≤ r * (r * A / 2) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by ring

/-- The axial error costs at most six additional units of squared distortion. -/
private lemma global_constants {d N m r S A U : ℝ}
    (hD : 1 ≤ D) (hd : 1 ≤ d) (hU : 1 ≤ U) (hS : 0 ≤ S) (hSA : S ≤ A)
    (hm : m = 2 * d * U * r) (hhalf : 2 * N = m) :
    d * (12 * r ^ 2 * (U * S) + 12 * (r * Real.sqrt A) ^ 2) +
      192 * D ^ 2 * N ^ 2 * (6 * S) ≤ (20 * D) ^ 2 * m ^ 2 * A := by
  have hA := hS.trans hSA
  have hd0 : 0 ≤ d := le_trans zero_le_one hd
  have hU0 : 0 ≤ U := le_trans zero_le_one hU
  have hdU : 1 ≤ d * U := one_le_mul_of_one_le_of_one_le hd hU
  have hquad : d * U ≤ D ^ 2 * (d * U) ^ 2 := by
    calc
      _ ≤ (d * U) ^ 2 := le_self_pow₀ hdU (by decide)
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hD)
  rw [mul_pow r, Real.sq_sqrt hA]
  calc
    _ ≤ d * (12 * r ^ 2 * (U * A) + 12 * (r ^ 2 * (U * A))) +
        192 * D ^ 2 * N ^ 2 * (6 * A) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hd0
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSA hU0) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hA hU) (sq_nonneg _))
            (by norm_num)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSA (by norm_num))
          (by positivity)
    _ = d * U * (24 * r ^ 2 * A) + 288 * D ^ 2 * m ^ 2 * A := by rw [← hhalf]; ring
    _ ≤ D ^ 2 * (d * U) ^ 2 * (24 * r ^ 2 * A) + 288 * D ^ 2 * m ^ 2 * A :=
      add_le_add (mul_le_mul_of_nonneg_right hquad (by positivity)) le_rfl
    _ = 294 * D ^ 2 * m ^ 2 * A := by rw [hm]; ring
    _ ≤ _ := by linarith only [show 0 ≤ D ^ 2 * m ^ 2 * A by positivity]

variable {n m r : ℕ} [NeZero m]

private lemma global_energy_nonneg (f : Tor n m → X) : 0 ≤ energy f := by
  unfold energy
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

private lemma global_budget (f : Tor n m → X) :
    (𝔼 x, budget f x) = (3 : ℝ) ^ n * energy f := by
  unfold budget energy
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  rw [← Fintype.card_mul_expect]
  simp only [Cube, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private lemma global_cost {t : ℝ} {p : X → H} (hp : AtScale D t p)
    (f : Tor n m → X) :
    (∑ j : Fin n, 𝔼 x, cost (face (p ∘ f) j) j x) ≤ 6 * energy f := by
  rw [← Finset.expect_sum_comm, energy, Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ => smooth hp f x

private lemma global_sum [NeZero r] {t : ℝ} {p : X → H} (hD : 1 ≤ D) (ht : 0 < t)
    (hp : AtScale D t p) (f : Tor n m → X) (N : ℕ) (hr : r ≤ m)
    (hsmall : ((m : ℝ) / r) ^ n * (16 * D ^ 2 * ((N : ℝ) + 1) * (𝔼 x, budget f x))
      ≤ t ^ 2 / 2) :
    (∑ j : Fin n, 𝔼 x, jump f j N x) ≤
      (n : ℝ) * (12 * (r : ℝ) ^ 2 * (𝔼 x, budget f x) + 12 * t ^ 2) +
      192 * D ^ 2 * (N : ℝ) ^ 2 * (6 * energy f) := by
  calc
    _ ≤ ∑ j : Fin n, (12 * (r : ℝ) ^ 2 * (𝔼 x, budget f x) + 12 * t ^ 2 +
        192 * D ^ 2 * (N : ℝ) ^ 2 * (𝔼 x, cost (face (p ∘ f) j) j x)) :=
      Finset.sum_le_sum fun j _ => axis_estimate hD ht hp f j N hr hsmall
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (global_cost hp f) (by positivity))

/-- Ding–Lee–Peres Question 1.14, with a uniform metric cotype bound. -/
theorem ding_lee_peres (hD : 1 ≤ D)
    (hemb : ∀ t : ℝ, 0 < t → ∃ p : X → H, AtScale D t p) :
    MetricCotypeTwo X (20 * D) := by
  intro n hn
  let q : ℕ := 2 * n * 3 ^ n
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨r, hr⟩ := exists_nat_gt (32 * D ^ 2 * (3 : ℝ) ^ n * (q : ℝ) ^ (n + 1))
  have hrR : 0 < (r : ℝ) := lt_of_le_of_lt (by positivity) hr
  have hrN : 0 < r := by exact_mod_cast hrR
  let : NeZero r := ⟨hrN.ne'⟩
  let m := q * r
  have hm : 0 < m := Nat.mul_pos hq hrN
  let : NeZero m := ⟨hm.ne'⟩
  have hmr : r ≤ m := Nat.le_mul_of_pos_left r hq
  have heven : Even m := ⟨n * 3 ^ n * r, by dsimp [m, q]; ring⟩
  refine ⟨m, inferInstance, heven, ?_⟩
  intro f
  let N := m / 2
  have hhalf : 2 * N = m := Nat.mul_div_cancel' heven.two_dvd
  have hNm : N + 1 ≤ m := by omega
  have hmR : (m : ℝ) = (q : ℝ) * r := Nat.cast_mul q r
  have hmR' : (m : ℝ) = 2 * (n : ℝ) * (3 : ℝ) ^ n * r := by
    rw [hmR]
    unfold q
    push_cast
    rfl
  have hS := global_energy_nonneg f
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  refine global_close (by positivity) ?_
  intro A hSA
  have hA := lt_of_le_of_lt hS hSA
  have ht : 0 < (r : ℝ) * Real.sqrt A := mul_pos hrR (Real.sqrt_pos.2 hA)
  obtain ⟨p, hp⟩ := hemb _ ht
  have hsmall : ((m : ℝ) / r) ^ n *
      (16 * D ^ 2 * ((N : ℝ) + 1) * (𝔼 x, budget f x)) ≤
        ((r : ℝ) * Real.sqrt A) ^ 2 / 2 := by
    rw [global_budget]
    exact global_small n (by positivity) (by positivity) (by positivity) hS hSA.le
      hrR hr.le (by exact_mod_cast hNm) hmR
  refine (global_sum hD ht hp f N hmr hsmall).trans ?_
  rw [global_budget]
  exact global_constants hD (by exact_mod_cast (show 1 ≤ n from hn)) (one_le_pow₀ (by norm_num)) hS hSA.le
    hmR' (by exact_mod_cast hhalf)

end Threshold
