import Policies

/-! Two ordinary single rescales, followed by a decision at a common
output boundary. This file separates the selector test from the sufficient
small-perturbation bound. No floating-point runtime semantics are assumed. -/

namespace RoundAudit.Bracket

variable {ι : Type}

def Adjacent (l h y : ι → ℤ) : Prop :=
  ∀ i, l i ≤ y i ∧ y i ≤ h i ∧ h i ≤ l i + 1

def Good (l h y : ι → ℤ) : Prop :=
  Adjacent l h y ∧ ∃ t : ℤ → ℤ, (∀ k, k ≤ t k ∧ t k ≤ k + 1) ∧
    ∀ i, min (h i) (t (l i)) = y i

/-- An exact one-bit-per-boundary test, including saturation. -/
theorem selector_iff {l h y : ι → ℤ} (a : Adjacent l h y) :
    Good l h y ↔
      ∀ i j, l i < h i → l j < h j → l i = l j → y i = y j := by
  classical
  constructor
  · rintro ⟨_,t,_,ht⟩ i j i' j' e
    have b := a i
    have c := a j
    rw [← ht i, ← ht j, e, show h i = h j by omega]
  · intro unique
    let t := fun k : ℤ => if ∃ i, l i = k ∧ y i = k+1 then k+1 else k
    refine ⟨a,t,fun k => ?_,fun i => ?_⟩
    · unfold t
      split <;> omega
    have b := a i
    unfold t
    split
    · next found =>
        obtain ⟨j,e,hj⟩ := found
        have c := a j
        by_cases same : l i < h i
        · have := unique i j same (by omega) e.symm
          omega
        · omega
    · next none =>
        have neq : y i ≠ l i+1 := fun h => none ⟨i,rfl,h⟩
        omega

/-- Narrowing around the same target preserves *the very same* table. -/
theorem restrict {l h y l' h' : ι → ℤ} (ok : Good l h y)
    (n : ∀ i, l i ≤ l' i ∧ l' i ≤ y i ∧ y i ≤ h' i ∧ h' i ≤ h i) :
    Good l' h' y := by
  obtain ⟨a,t,r,e⟩ := ok
  constructor
  · intro i
    have := n i
    have := a i
    omega
  refine ⟨t,r,fun i => ?_⟩
  have := a i
  have := n i
  have := e i
  have := r (l' i)
  by_cases eq : l i = l' i
  · rw [← eq]
    omega
  · omega

/-- Increasing and decreasing rows can share the same multiplier pair.
The lower endpoint is the greatest legal choice for a left endpoint.
The upper endpoint is the least legal choice for a right endpoint. -/
theorem tight {f : ι → ℤ → ℤ} {y : ι → ℤ}
    (ord : ∀ i, Monotone (f i) ∨ Antitone (f i))
    (u v : ℤ) (cover : ∀ i, min (f i u) (f i v) ≤ y i ∧
                               y i ≤ max (f i u) (f i v))
    (p q : ℤ) (hp : p ≤ u) (hq : v ≤ q) (uv : u ≤ v)
    (w : Good (fun i => min (f i p) (f i q)) (fun i => max (f i p) (f i q)) y) :
    Good (fun i => min (f i u) (f i v)) (fun i => max (f i u) (f i v)) y := by
  refine restrict w (fun i => ?_)
  have := cover i
  rcases ord i with m|m
  · have := m hp
    have := m hq
    have := m uv
    omega
  · have := m hp
    have := m hq
    have := m uv
    omega

open RoundAudit.Policies

def clip (z k : ℤ) := output z k (-128) 127

def res (b z p : ℤ) := clip z (single p b)

theorem ordered {b z u v : ℤ} (hb : 0 < b) (h : u ≤ v) :
    res b z u ≤ res b z v := by
  have : single u b ≤ single v b := Int.ediv_le_ediv (by omega) (by omega)
  unfold res clip output
  omega

def left (q x : ℤ) := q*x - 4096*|x|
def right (q x : ℤ) := q*x + 4096*|x|

/-- The products with multipliers q-4096 and q+4096 give the two
endpoints for any integer q. Both multipliers are nonnegative when q ≥ 4096. -/
theorem endpoints (q x : ℤ) :
    min ((q-4096)*x) ((q+4096)*x) = left q x ∧
    max ((q-4096)*x) ((q+4096)*x) = right q x := by
  unfold left right
  simp only [add_mul,sub_mul]
  rcases le_total 0 x with n|n
  · rw [abs_of_nonneg n]
    omega
  · rw [abs_of_nonpos n]
    omega

theorem separated (q x y : ℤ) (hq : 536870912 ≤ q)
    (xl : -65025 ≤ x) (yu : y ≤ 65025) (o : x < y) :
    right q x ≤ left q y := by
  have h : q*1 ≤ q*(y-x) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [mul_one,mul_sub] at h
  have a : |x| ≤ 65025 := abs_le.mpr (by omega)
  have b : |y| ≤ 65025 := abs_le.mpr (by omega)
  unfold left right
  omega

theorem step (b z u v : ℤ) (hb : 0 < b) (h : v ≤ u+2*b) :
    res b z v ≤ res b z u+1 := by
  have le := Int.ediv_le_ediv (a := v+b) (b := u+b+2*b) (c := 2*b) (by omega) (by omega)
  rw [Int.add_ediv_of_dvd_right (dvd_refl (2*b)),Int.ediv_self (by omega)] at le
  unfold res clip output single
  omega

/-- At large scales a wide numerator gap can occur only after clipping. -/
theorem adjacent (q b z x : ℤ) (hq : 536870912 ≤ q) (hb : 0 < b)
    (hz : -128 ≤ z ∧ z ≤ 127) :
    res b z (right q x) ≤ res b z (left q x)+1 := by
  by_cases h : 8192*|x| ≤ 2*b
  · apply step _ _ _ _ hb
    unfold right left
    omega
  unfold res clip output single left right
  rcases le_total 0 x with n|n
  · have r : 536870912*x ≤ q*x := mul_le_mul_of_nonneg_right hq n
    rw [abs_of_nonneg n] at *
    have : 255 ≤ (q*x-4096*x+b)/(2*b) := by
      rw [Int.le_ediv_iff_mul_le (by omega)]
      omega
    omega
  · have r : q*x ≤ 536870912*x := mul_le_mul_of_nonpos_right hq n
    rw [abs_of_nonpos n] at *
    have : (q*x+4096*(-x)+b)/(2*b) < -254 := by
      rw [Int.ediv_lt_iff_lt_mul (by omega)]
      omega
    omega

/-- Rounding to a nearby integer with either tie convention suffices.
Here k is a signed integer before the output offset and clipping. -/
theorem bracketed (q b z x k : ℤ) (hb : 0 < b)
    (e : |2*b*k - q*x| < b+4096*|x|) :
    res b z (left q x) ≤ clip z k ∧ clip z k ≤ res b z (right q x) := by
  have a := abs_lt.mp e
  have l : single (left q x) b < k+1 := by
    unfold single left
    rw [Int.ediv_lt_iff_lt_mul (by omega),add_mul,one_mul,mul_comm k]
    omega
  have r : k ≤ single (right q x) b := by
    unfold single right
    rw [Int.le_ediv_iff_mul_le (by omega),mul_comm k]
    omega
  unfold res clip output
  omega

theorem near_table {q b z : ℤ} (hq : 536870912 ≤ q) (hb : 0 < b)
    (hz : -128 ≤ z ∧ z ≤ 127)
    (x k : ι → ℤ) (bound : ∀ i, -65025 ≤ x i ∧ x i ≤ 65025)
    (same : ∀ i j, x i = x j → k i = k j)
    (e : ∀ i, |2*b*k i - q*x i| < b+4096*|x i|) :
    Good (fun i => res b z (left q (x i))) (fun i => res b z (right q (x i)))
         (fun i => clip z (k i)) := by
  have a : Adjacent (fun i => res b z (left q (x i))) (fun i => res b z (right q (x i)))
         (fun i => clip z (k i)) := by
    intro i
    have h := bracketed q b z _ _ hb (e i)
    exact ⟨h.1,h.2,adjacent q b z _ hq hb hz⟩
  rw [selector_iff a]
  intro i j hi hj eq
  rcases lt_trichotomy (x i) (x j) with o|o|o
  · have h := ordered (z := z) hb (separated q _ _ hq (bound i).1 (bound j).2 o)
    omega
  · rw [same i j o]
  · have h := ordered (z := z) hb (separated q _ _ hq (bound j).1 (bound i).2 o)
    omega

/-- A nearest-integer result for a perturbed rational product.
The common extra factor g can depend on the row. The 4095 units are
measured in coefficient units, before division by 2*b. -/
theorem perturbation {q b x k g n : ℤ} (hb : 0 < b) (hg : 0 < g)
    (near : |g*(2*b*k) - n| ≤ g*b)
    (noise : |n - g*(q*x)| ≤ g*(4095*|x|)) :
    |2*b*k - q*x| < b+4096*|x| := by
  have a := abs_le.mp near
  have c := abs_le.mp noise
  have r : |2*b*k - q*x| ≤ b+4095*|x| := by
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hg
      rw [mul_neg,mul_add,mul_sub]
      omega
    · apply le_of_mul_le_mul_left _ hg
      rw [mul_add,mul_sub]
      omega
  by_cases h : x = 0
  · rw [h,mul_zero,sub_zero,abs_zero,mul_zero,add_zero] at r ⊢
    rcases lt_trichotomy k 0 with l|e|t
    · have neg := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ 2*b by omega)
      rw [mul_neg_one] at neg
      have := abs_le.mp r
      omega
    · rw [e,mul_zero,abs_zero]
      exact hb
    · have pos := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 2*b by omega)
      rw [mul_one] at pos
      have := abs_le.mp r
      omega
  · have := abs_pos.mpr h
    omega

end RoundAudit.Bracket
