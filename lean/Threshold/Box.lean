import Threshold.Basic

/-! Energy and counting estimates for short boxes in a discrete torus. -/
noncomputable section
open scoped BigOperators

namespace Threshold

variable {n m r : ℕ}

/-- At time k, every coordinate has advanced k units or reached its destination. -/
private def boxPath (m : ℕ) (b : Box n r) (k : ℕ) : Tor n m :=
  fun i => (min k (b i).val : ℕ)

private def boxMove (b : Box n r) (k : ℕ) : Cube n :=
  fun i => if k < (b i).val then 1 else 0

private lemma boxPath_succ (m : ℕ) (b : Box n r) (k : ℕ) :
    boxPath m b (k + 1) = boxPath m b k + step m (boxMove b k) := by
  funext i
  by_cases h : k < (b i).val
  · simp [boxPath, boxMove, step, h, min_eq_left h.le]
  · have h' : (b i).val ≤ k := Nat.le_of_not_lt h
    have h'' : (b i).val ≤ k + 1 := h'.trans (Nat.le_succ k)
    simp [boxPath, boxMove, step, h, min_eq_right h', min_eq_right h'']

variable {X : Type*} [MetricSpace X]

private lemma box_path_cost (f : Tor n m → X) (b : Box n r) (x : Tor n m) :
    dist (f (x + shift m b)) (f x) ^ 2 ≤
      (r : ℝ) * ∑ k ∈ Finset.range r, budget f (x + boxPath m b k) := by
  let p : ℕ → X := fun k => f (x + boxPath m b k)
  have h₀ : boxPath m b 0 = 0 := by
    funext i
    simp [boxPath]
  have hr : boxPath m b r = shift m b := by
    funext i
    simp [boxPath, shift]
  have hstart : p 0 = f x := by simp [p, h₀]
  have hfinish : p r = f (x + shift m b) := by simp [p, hr]
  calc
    dist (f (x + shift m b)) (f x) ^ 2 = dist (p 0) (p r) ^ 2 := by
      rw [hstart, hfinish, dist_comm]
    _ ≤ (∑ k ∈ Finset.range r, dist (p k) (p (k + 1))) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (dist_le_range_sum_dist p r) 2
    _ ≤ (r : ℝ) * ∑ k ∈ Finset.range r, dist (p k) (p (k + 1)) ^ 2 := by
      simpa only [Finset.card_range] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range r)
          (f := fun k => dist (p k) (p (k + 1))))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
      apply Finset.sum_le_sum
      intro k _
      dsimp only [p]
      rw [boxPath_succ, ← add_assoc, dist_comm]
      unfold budget
      exact Finset.single_le_sum
        (f := fun e : Cube n =>
          dist (f (x + boxPath m b k + step m e)) (f (x + boxPath m b k)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (boxMove b k))

variable [NeZero m]

/-- Traverse a box displacement in parallel and average over the starting point. -/
theorem box_energy (f : Tor n m → X) (b : Box n r) :
    (𝔼 x, dist (f (x + shift m b)) (f x) ^ 2) ≤
      (r : ℝ) ^ 2 * 𝔼 x, budget f x := by
  have htrans (v : Tor n m) :
      (𝔼 x, budget f (x + v)) = 𝔼 x, budget f x :=
    Fintype.expect_equiv (Equiv.addRight v) (fun x => budget f (x + v))
      (budget f) (fun _ => rfl)
  calc
    _ ≤ 𝔼 x, (r : ℝ) * ∑ k ∈ Finset.range r, budget f (x + boxPath m b k) :=
      Finset.expect_le_expect (fun x _ => box_path_cost f b x)
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
      simp only [htrans, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, mul_assoc]

variable [NeZero r]

/-- The box maps injectively to the torus when its side does not exceed the period. -/
theorem box_bound (hr : r ≤ m) (a : Tor n m → ℝ) (ha : ∀ x, 0 ≤ a x) (x : Tor n m) :
    (𝔼 b : Box n r, a (x + shift m b)) ≤ ((m : ℝ) / r) ^ n * 𝔼 y, a y := by
  classical
  let ι : Box n r → Tor n m := fun b => x + shift m b
  have hinj : Function.Injective ι := by
    intro b c h
    change x + shift m b = x + shift m c at h
    have heq := add_left_cancel h
    funext i
    apply Fin.ext
    have he := congrArg ZMod.val (congrFun heq i)
    simpa only [shift, ZMod.val_natCast_of_lt ((b i).isLt.trans_le hr),
      ZMod.val_natCast_of_lt ((c i).isLt.trans_le hr)] using he
  have hs : (∑ b : Box n r, a (x + shift m b)) ≤ ∑ y, a y := by
    calc
      (∑ b : Box n r, a (ι b)) = ∑ y ∈ Finset.univ.image ι, a y :=
        (Finset.sum_image hinj.injOn).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg ha
  rw [← Fintype.card_mul_expect (fun b : Box n r => a (x + shift m b)),
      ← Fintype.card_mul_expect a] at hs
  simp only [Box, Tor, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] at hs
  have hrpos : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hrpos n), mul_comm _ ((r : ℝ) ^ n)]
  exact hs

end Threshold
