import Threshold.Basic

/-! Transferring a jump estimate from good translates to the whole torus. -/
open scoped BigOperators
namespace Threshold

variable {X : Type*} [MetricSpace X]

private theorem transfer_four_points (p q p' q' : X) {A : ℝ}
    (h : dist p' q' ^ 2 ≤ A) :
    dist p q ^ 2 ≤ 3 * (dist p' p ^ 2 + dist q' q ^ 2 + A) := by
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle4_left p' q' p q) 2
  linear_combination ht + 3 * h + sq_nonneg (dist p' p - dist q' q) +
    sq_nonneg (dist p' p - dist p' q') + sq_nonneg (dist q' q - dist p' q')

private theorem transfer_translate {G : Type*} [AddGroup G] [Fintype G]
    (g : G → ℝ) (v : G) : (𝔼 x, g (x + v)) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight v) (fun x => g (x + v)) g (fun _ => rfl)

variable {n m r : ℕ} [NeZero m] [NeZero r]

/-- A good translate controls the middle leg. The two outer legs each cost at most
`B` on average, and the mean bad weight is absorbed at each starting point. -/
theorem transfer (f : Tor n m → X) (j : Fin n) (N : ℕ) (a bad : Tor n m → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ bad x)
    (hg : ∀ x, bad x ≤ 1 → jump f j N x ≤ a x)
    (hs : ∀ x, (𝔼 b : Box n r, bad (x + shift m b)) ≤ 1 / 2)
    (B : ℝ) (hd : ∀ b : Box n r, (𝔼 x, dist (f (x + shift m b)) (f x) ^ 2) ≤ B) :
    (𝔼 x, jump f j N x) ≤ 12 * B + 6 * 𝔼 x, a x := by
  let : Nonempty (Box n r) := ⟨fun _ => 0⟩
  let d (b : Box n r) (x : Tor n m) := dist (f (x + shift m b)) (f x) ^ 2
  let c (b : Box n r) (x : Tor n m) :=
    d b (x + N • axis m j) + d b x + a (x + shift m b)
  have hj (x : Tor n m) : 0 ≤ jump f j N x := sq_nonneg _
  have hp (x : Tor n m) (b : Box n r) :
      jump f j N x ≤ bad (x + shift m b) * jump f j N x + 3 * c b x := by
    by_cases h : bad (x + shift m b) ≤ 1
    · have hmid := hg (x + shift m b) h
      unfold jump at hmid
      rw [add_right_comm x (shift m b) (N • axis m j)] at hmid
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (hb (x + shift m b)) (hj x)))
      exact transfer_four_points (f (x + N • axis m j)) (f x)
        (f (x + N • axis m j + shift m b)) (f (x + shift m b)) hmid
    · have hc : 0 ≤ c b x :=
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (ha _)
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hc))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_of_not_ge h) (hj x)
  -- First average over the box, keeping the original jump fixed.
  have hbox (x : Tor n m) : jump f j N x ≤ 6 * 𝔼 b : Box n r, c b x := by
    have h : jump f j N x ≤
        𝔼 b : Box n r, (bad (x + shift m b) * jump f j N x + 3 * c b x) :=
      Finset.le_expect Finset.univ_nonempty (fun b _ => hp x b)
    rw [Finset.expect_add_distrib, ← Finset.expect_mul, ← Finset.mul_expect] at h
    linarith only [h, mul_le_mul_of_nonneg_right (hs x) (hj x)]
  -- For each fixed shift, translation invariance controls both endpoints.
  have htor (b : Box n r) : (𝔼 x, c b x) ≤ 2 * B + 𝔼 x, a x := by
    unfold c
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
      transfer_translate (d b) (N • axis m j), transfer_translate a (shift m b)]
    have hb' : (𝔼 x, d b x) ≤ B := hd b
    linarith only [hb']
  calc
    (𝔼 x, jump f j N x) ≤ 𝔼 x, 6 * 𝔼 b : Box n r, c b x :=
      Finset.expect_le_expect (fun x _ => hbox x)
    _ = 6 * 𝔼 b : Box n r, 𝔼 x, c b x := by
      rw [← Finset.mul_expect, Finset.expect_comm]
    _ ≤ 6 * (2 * B + 𝔼 x, a x) :=
      mul_le_mul_of_nonneg_left
        (Finset.expect_le Finset.univ_nonempty (fun b _ => htor b)) (by norm_num)
    _ = 12 * B + 6 * 𝔼 x, a x := by ring

end Threshold
