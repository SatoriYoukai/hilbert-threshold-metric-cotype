import Mathlib

/-! Finite tori and the threshold hypothesis. -/
noncomputable section
open scoped BigOperators NNRat
namespace Threshold
universe u v

abbrev Tor (n m : ℕ) := Fin n → ZMod m
abbrev Cube (n : ℕ) := Fin n → Fin 3
abbrev Box (n r : ℕ) := Fin n → Fin r

variable {n m r : ℕ}
def axis (m : ℕ) (j : Fin n) : Tor n m := fun i => if i = j then 1 else 0
def step (m : ℕ) (e : Cube n) : Tor n m :=
  fun i => if e i = 0 then 0 else if e i = 1 then 1 else -1
def shift (m : ℕ) (b : Box n r) : Tor n m := fun i => (b i).val
def chi (j : Fin n) (e : Cube n) : ℝ :=
  if e j = 0 then -1 else if e j = 1 then 1 else 0

variable {X : Type u} [MetricSpace X] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]
scoped instance (priority := low) nnratModule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Module ℚ≥0 E :=
  Module.compHom E (algebraMap ℚ≥0 ℝ)

def AtScale (D t : ℝ) (p : X → H) : Prop :=
  (∀ x y, dist (p x) (p y) ≤ dist x y) ∧
  ∀ x y, t ≤ dist x y → t / D ≤ dist (p x) (p y)

def budget (f : Tor n m → X) (x : Tor n m) : ℝ :=
  ∑ e : Cube n, dist (f (x + step m e)) (f x) ^ 2

def energy [NeZero m] (f : Tor n m → X) : ℝ :=
  𝔼 x, 𝔼 e : Cube n, dist (f (x + step m e)) (f x) ^ 2

def face (F : Tor n m → H) (j : Fin n) (x : Tor n m) : H :=
  𝔼 e : Cube n, F (x + step m (Function.update e j 0))

def cost {Y : Type*} [MetricSpace Y] (f : Tor n m → Y) (j : Fin n) (x : Tor n m) : ℝ :=
  dist (f (x + axis m j)) (f x) ^ 2

def along (j : Fin n) (N : ℕ) (a : Tor n m → ℝ) (x : Tor n m) : ℝ :=
  ∑ k ∈ Finset.range N, a (x + k • axis m j)

def jump (f : Tor n m → X) (j : Fin n) (N : ℕ) (x : Tor n m) : ℝ :=
  dist (f (x + N • axis m j)) (f x) ^ 2

def MetricCotypeTwo (X : Type u) [MetricSpace X] (Γ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (m : ℕ) (_hm : NeZero m), Even m ∧
    ∀ f : Tor n m → X, (∑ j : Fin n, 𝔼 x, jump f j (m / 2) x) ≤
      Γ ^ 2 * (m : ℝ) ^ 2 * energy f

end Threshold
