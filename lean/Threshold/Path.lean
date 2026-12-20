import Threshold.Basic

/-! Control of a coordinate jump on a path of small local budgets. -/
noncomputable section
open scoped BigOperators NNRat
namespace Threshold

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X : Type*} [MetricSpace X] {p : X → H} {D t : ℝ}

/-- A finite average stays in every closed ball containing all the summands. -/
private theorem path_average {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → H) (y : H) (r : ℝ) (ha : ∀ i, dist (a i) y ≤ r) :
    dist (𝔼 i, a i) y ≤ r := by
  have hsmul (q : ℚ≥0) (z : H) : ‖q • z‖ = q • ‖z‖ := by
    rw [← NNRat.cast_smul_eq_nnqsmul ℝ q z, ← NNRat.cast_smul_eq_nnqsmul ℝ q ‖z‖,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (q : ℝ)), smul_eq_mul]
  calc
    dist (𝔼 i, a i) y = ‖𝔼 i, (a i - y)‖ := by
      rw [dist_eq_norm, Finset.expect_sub_distrib, Fintype.expect_const]
    _ ≤ 𝔼 i, ‖a i - y‖ :=
      Finset.le_expect_of_subadditive (m := fun z : H => ‖z‖)
        (f := fun i => a i - y) (s := Finset.univ)
        norm_zero norm_add_le (fun _ z => hsmul _ z)
    _ ≤ r := Finset.expect_le Finset.univ_nonempty (fun i _ => by
      simpa only [dist_eq_norm] using ha i)

/-- A checkpoint at distance less than t from the current point can be retained
until the first crossing. Each crossing is paid for by the variation of v. -/
private theorem path_variation (hD : 0 < D) (ht : 0 < t)
    {Y : Type*} [MetricSpace Y] (u : ℕ → X) (v : ℕ → Y) (N : ℕ)
    (hstep : ∀ k < N, dist (u (k+1)) (u k) ≤ t)
    (hsep : ∀ i ≤ N, ∀ k ≤ N,
      t ≤ dist (u k) (u i) → t ≤ 2 * D * dist (v k) (v i)) :
    dist (u N) (u 0) ≤ 4 * D * (∑ k ∈ Finset.range N, dist (v (k+1)) (v k)) + t := by
  let S (k : ℕ) := ∑ r ∈ Finset.range k, dist (v (r+1)) (v r)
  have hS (i k : ℕ) (hik : i ≤ k) : S i + dist (v k) (v i) ≤ S k := by
    induction k with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      simp
    | succ k ih =>
      by_cases hi : i = k + 1
      · subst i
        simp
      · have hs : S (k+1) = S k + dist (v (k+1)) (v k) := by
          simp only [S, Finset.sum_range_succ]
        linarith only [hs, ih (by omega), dist_triangle (v (k+1)) (v k) (v i)]
  have hcheckpoint (k : ℕ) (hk : k ≤ N) :
      ∃ i ≤ k, dist (u i) (u 0) ≤ 4 * D * S i ∧ dist (u k) (u i) < t := by
    induction k with
    | zero => exact ⟨0, le_rfl, by simp [S], by simpa using ht⟩
    | succ k ih =>
      obtain ⟨i, hi, hic, hki⟩ := ih (by omega)
      by_cases h : dist (u (k+1)) (u i) < t
      · exact ⟨i, by omega, hic, h⟩
      · have hcross := hsep i (by omega) (k+1) hk (le_of_not_gt h)
        have hlen : dist (u (k+1)) (u i) ≤ 2*t := by
          linarith only [hstep k (by omega), hki, dist_triangle (u (k+1)) (u k) (u i)]
        have hv := mul_le_mul_of_nonneg_left (hS i (k+1) (by omega)) hD.le
        refine ⟨k+1, le_rfl, ?_, by simpa using ht⟩
        linarith only [dist_triangle (u (k+1)) (u i) (u 0), hlen, hic, hcross, hv]
  obtain ⟨i, hi, hic, hNi⟩ := hcheckpoint N le_rfl
  have hmono : S i ≤ S N := (le_add_of_nonneg_right dist_nonneg).trans (hS i N hi)
  change dist (u N) (u 0) ≤ 4 * D * S N + t
  linarith only [dist_triangle (u N) (u i) (u 0), hic, hNi,
    mul_le_mul_of_nonneg_left hmono hD.le]

private theorem path_squared (hD : 0 < D) (ht : 0 < t)
    {Y : Type*} [MetricSpace Y] (u : ℕ → X) (v : ℕ → Y) (N : ℕ)
    (hstep : ∀ k < N, dist (u (k+1)) (u k) ≤ t)
    (hsep : ∀ i ≤ N, ∀ k ≤ N,
      t ≤ dist (u k) (u i) → t ≤ 2 * D * dist (v k) (v i)) :
    dist (u N) (u 0) ^ 2 ≤ 2 * t^2 + 32 * D^2 * (N : ℝ) *
      (∑ k ∈ Finset.range N, dist (v (k+1)) (v k) ^ 2) := by
  let a (k : ℕ) := dist (v (k+1)) (v k)
  let L := ∑ k ∈ Finset.range N, a k
  have h : dist (u N) (u 0) ≤ 4 * D * L + t :=
    path_variation hD ht u v N hstep hsep
  have hcs : L^2 ≤ (N : ℝ) * ∑ k ∈ Finset.range N, a k ^ 2 := by
    simpa only [Finset.card_range, L] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := a))
  calc
    dist (u N) (u 0) ^ 2 ≤ (4 * D * L + t)^2 := pow_le_pow_left₀ dist_nonneg h 2
    _ ≤ 2 * t^2 + 32 * D^2 * L^2 := by linarith only [sq_nonneg (4 * D * L - t)]
    _ ≤ 2 * t^2 + 32 * D^2 * (N : ℝ) * (∑ k ∈ Finset.range N, a k ^ 2) := by
      rw [mul_assoc (32 * D^2) (N : ℝ)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hcs (by positivity)) _

/-- The local budget controls every one of its cube increments. -/
private theorem path_increment (hD : 0 < D) (ht : 0 < t)
    (f : Tor n m → X) (j : Fin n) (N : ℕ) (x : Tor n m)
    (hq : 16 * D^2 * along j (N+1) (budget f) x ≤ t^2)
    (k : ℕ) (hk : k ≤ N) (e : Cube n) :
    dist (f (x + k • axis m j + step m e)) (f (x + k • axis m j)) ≤ t / (4 * D) := by
  let z := x + k • axis m j
  have he : dist (f (z + step m e)) (f z) ^ 2 ≤ budget f z := by
    unfold budget
    exact Finset.single_le_sum (f := fun b : Cube n => dist (f (z + step m b)) (f z) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  have hk' : budget f z ≤ along j (N+1) (budget f) x := by
    unfold along
    exact Finset.single_le_sum (f := fun i : ℕ => budget f (x + i • axis m j))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  apply (le_div_iff₀ (by positivity : 0 < 4 * D)).mpr
  apply le_of_sq_le_sq _ ht.le
  calc
    (dist (f (z + step m e)) (f z) * (4 * D))^2 =
        16 * D^2 * dist (f (z + step m e)) (f z)^2 := by ring
    _ ≤ 16 * D^2 * along j (N+1) (budget f) x :=
      mul_le_mul_of_nonneg_left (he.trans hk') (by positivity)
    _ ≤ t^2 := hq

theorem good_path (hD : 1 ≤ D) (ht : 0 < t) (hp : AtScale D t p)
    (f : Tor n m → X) (j : Fin n) (N : ℕ) (x : Tor n m)
    (hq : 16 * D^2 * along j (N+1) (budget f) x ≤ t^2) :
    jump f j N x ≤ 2 * t^2 + 32 * D^2 * (N : ℝ) *
      along j N (cost (face (p ∘ f) j) j) x := by
  have hD0 : 0 < D := by linarith
  let z (k : ℕ) := x + k • axis m j
  let u (k : ℕ) := f (z k)
  let v (k : ℕ) := face (p ∘ f) j (z k)
  have hz (k : ℕ) : z (k+1) = z k + axis m j := by
    simp only [z, succ_nsmul, add_assoc]
  have hinc (k : ℕ) (hk : k ≤ N) (e : Cube n) :
      dist (f (z k + step m e)) (f (z k)) ≤ t / (4 * D) :=
    path_increment hD0 ht f j N x hq k hk e
  have hclose (k : ℕ) (hk : k ≤ N) : dist (v k) (p (u k)) ≤ t / (4 * D) := by
    unfold v face
    apply path_average
    intro e
    exact (hp.1 _ _).trans (hinc k hk (Function.update e j 0))
  have hstep (k : ℕ) (hk : k < N) : dist (u (k+1)) (u k) ≤ t := by
    let e : Cube n := fun i => if i = j then 1 else 0
    have he : step m e = axis m j := by
      funext i
      by_cases h : i = j <;> simp [step, e, axis, h]
    have hi := hinc k hk.le e
    rw [he] at hi
    unfold u
    rw [hz]
    exact hi.trans (div_le_self ht.le (by linarith))
  have hsep (i : ℕ) (hi : i ≤ N) (k : ℕ) (hk : k ≤ N)
      (h : t ≤ dist (u k) (u i)) : t ≤ 2 * D * dist (v k) (v i) := by
    have hd : t / D ≤ t / (4 * D) + dist (v k) (v i) + t / (4 * D) := by
      have hck := hclose k hk
      rw [dist_comm] at hck
      linarith only [hp.2 _ _ h, hck, hclose i hi,
        dist_triangle (p (u k)) (v k) (v i), dist_triangle (p (u k)) (v i) (p (u i))]
    field_simp at hd
    linarith only [hd]
  have h := path_squared hD0 ht u v N hstep hsep
  have h0 : z 0 = x := by simp [z]
  simp only [u, v, h0, hz] at h
  exact h

end Threshold
