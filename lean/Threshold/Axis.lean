import Threshold.Box
import Threshold.Path
import Threshold.Transfer

/-! From one path to the full second moment of an axial jump. -/
noncomputable section
open scoped BigOperators
namespace Threshold

variable {n m r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MetricSpace X] {p : X → H} {D t : ℝ}

/-- Each point of the torus appears the same number of times in a translated line sum. -/
private lemma axis_along_mean [NeZero m] (j : Fin n) (N : ℕ) (a : Tor n m → ℝ) :
    (𝔼 x, along j N a x) = (N : ℝ) * (𝔼 x, a x) := by
  have hshift (k : ℕ) : (𝔼 x, a (x + k • axis m j)) = 𝔼 x, a x :=
    Fintype.expect_equiv (Equiv.addRight (k • axis m j)) (fun x => a (x + k • axis m j)) a (fun _ => rfl)
  unfold along
  rw [Finset.expect_sum_comm]
  simp only [hshift, Finset.sum_const, Finset.card_range]
  rw [nsmul_eq_mul]

private lemma axis_along_nonneg (j : Fin n) (N : ℕ) {a : Tor n m → ℝ}
    (ha : ∀ y, 0 ≤ a y) (x : Tor n m) : 0 ≤ along j N a x :=
  Finset.sum_nonneg (fun _ _ => ha _)

private lemma axis_budget_nonneg (f : Tor n m → X) (x : Tor n m) : 0 ≤ budget f x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma axis_bad_small [NeZero m] (ht : 0 < t) (f : Tor n m → X) (j : Fin n) (N : ℕ)
    (hsmall : ((m : ℝ) / r) ^ n *
      (16 * D ^ 2 * ((N : ℝ) + 1) * (𝔼 x, budget f x)) ≤ t ^ 2 / 2) :
    ((m : ℝ) / r) ^ n * (𝔼 y, 16 * D ^ 2 * along j (N + 1) (budget f) y / t ^ 2)
      ≤ (1 : ℝ) / 2 := by
  rw [← Finset.expect_div, ← Finset.mul_expect, axis_along_mean, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < t ^ 2)).2
  push_cast
  calc
    _ = ((m : ℝ) / r) ^ n * (16 * D ^ 2 * ((N : ℝ) + 1) * (𝔼 x, budget f x)) := by ring
    _ ≤ t ^ 2 / 2 := hsmall
    _ = _ := by ring

variable [NeZero m] [NeZero r]

/-- A single scale controls the full second moment along the selected axis. -/
theorem axis_estimate (hD : 1 ≤ D) (ht : 0 < t) (hp : AtScale D t p)
    (f : Tor n m → X) (j : Fin n) (N : ℕ) (hr : r ≤ m)
    (hsmall : ((m : ℝ) / r) ^ n *
      (16 * D ^ 2 * ((N : ℝ) + 1) * (𝔼 x, budget f x)) ≤ t ^ 2 / 2) :
    (𝔼 x, jump f j N x) ≤ 12 * (r : ℝ) ^ 2 * (𝔼 x, budget f x) + 12 * t ^ 2 +
      192 * D ^ 2 * (N : ℝ) ^ 2 * (𝔼 x, cost (face (p ∘ f) j) j x) := by
  let bad : Tor n m → ℝ := fun y => 16 * D ^ 2 * along j (N + 1) (budget f) y / t ^ 2
  let a : Tor n m → ℝ := fun y =>
    2 * t ^ 2 + 32 * D ^ 2 * (N : ℝ) * along j N (cost (face (p ∘ f) j) j) y
  have ha : ∀ y, 0 ≤ a y := by
    intro y
    have hc : ∀ z, 0 ≤ cost (face (p ∘ f) j) j z := fun _ => sq_nonneg _
    exact add_nonneg (by positivity : 0 ≤ 2 * t ^ 2)
      (mul_nonneg (by positivity : 0 ≤ 32 * D ^ 2 * (N : ℝ)) (axis_along_nonneg j N hc y))
  have hb : ∀ y, 0 ≤ bad y := by
    intro y
    exact div_nonneg (mul_nonneg (by positivity : 0 ≤ 16 * D ^ 2)
      (axis_along_nonneg j (N + 1) (axis_budget_nonneg f) y)) (sq_nonneg t)
  have hg : ∀ y, bad y ≤ 1 → jump f j N y ≤ a y := by
    intro y hy
    apply good_path hD ht hp f j N y
    dsimp only [bad] at hy
    rw [div_le_iff₀ (by positivity : 0 < t ^ 2), one_mul] at hy
    exact hy
  have hs : ∀ x, (𝔼 b : Box n r, bad (x + shift m b)) ≤ 1 / 2 := by
    intro x
    exact (box_bound hr bad hb x).trans (axis_bad_small ht f j N hsmall)
  calc
    _ ≤ 12 * ((r : ℝ) ^ 2 * (𝔼 x, budget f x)) + 6 * (𝔼 x, a x) :=
      transfer f j N a bad ha hb hg hs _ (box_energy f)
    _ = _ := by
      dsimp only [a]
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, axis_along_mean]
      ring

end Threshold
