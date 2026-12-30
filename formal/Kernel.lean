import Rounding

/-!
# From a truncating scalar high multiply to the two affine floors

The scalar rule computes the high product with signed division that
truncates toward zero, then uses a signed remainder threshold. The theorem
below identifies these integer operations with the formulas in Rounding.
The special saturation case of two INT32_MIN operands is outside the domain
of a nonnegative multiplier.
-/

namespace RoundAudit

def truncatingHigh (p : Int) : Int :=
  (p + if p ≥ 0 then 1073741824 else 1 - 1073741824).tdiv 2147483648

theorem high_eq (p : Int) : truncatingHigh p = high p := by
  unfold truncatingHigh high
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  · have hm := Int.neg_tdiv (p + (1 - 1073741824)) 2147483648
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hm
    omega

/-- Remainder test used for division by a power of two. The same formula
makes sense for every positive even divisor. -/
def secondStage (u s : Int) : Int :=
  u / (s+s) + if u % (s+s) > s - 1 + (if u < 0 then 1 else 0) then 1 else 0

theorem second_eq (u s : Int) (hs : s ≥ 1) :
    secondStage u s = (u + s - (if u < 0 then 1 else 0)) / (s+s) := by
  have hd : s+s > 0 := by omega
  have ht := Int.ediv_add_emod' u (s+s)
  have hlo := Int.emod_nonneg u (by omega : s+s ≠ 0)
  have hhi := Int.emod_lt_of_pos u hd
  unfold secondStage
  symm
  rw [Int.ediv_eq_iff_of_pos hd]
  by_cases hn : u < 0
  · simp only [if_pos hn]
    split <;> rw [Int.add_mul] <;> simp only [Int.one_mul, Int.zero_mul] <;> omega
  · simp only [if_neg hn]
    split <;> rw [Int.add_mul] <;> simp only [Int.one_mul, Int.zero_mul] <;> omega

theorem scalar_eq (p s : Int) (hs : s ≥ 1) :
    secondStage (truncatingHigh p) s = legacy p s := by
  rw [high_eq, second_eq _ _ hs]
  rfl

/-- The numerical difference between the two floors is precisely the bit
that says whether the larger numerator is inside a residue window. -/
theorem window (n d w : Int) (hw : 0 < w) (hd : w ≤ d) :
    n / d - (n-w) / d = if n % d < w then 1 else 0 := by
  have hp : d > 0 := by omega
  have h := Int.ediv_add_emod' n d
  have hn := Int.emod_nonneg n (by omega : d ≠ 0)
  have hx := Int.emod_lt_of_pos n hp
  split
  · have a : (n-w)/d = n/d-1 := by
      rw [Int.ediv_eq_iff_of_pos hp, Int.sub_mul, Int.one_mul]
      omega
    omega
  · have a : (n-w)/d = n/d := by
      rw [Int.ediv_eq_iff_of_pos hp]
      omega
    omega

def top (p s : Int) : Int := p + s * 2147483648 + if p < 0 then 0 else 1073741824

def visibleHit (p s z lo hi : Int) : Int :=
  let n := top p s
  let d := (s+s) * 2147483648
  if lo < n / d + z ∧ n / d + z ≤ hi ∧ n % d < 1073741824 then 1 else 0

theorem scalar_hit (p s z lo hi : Int) (hs : s ≥ 1) (hl : lo ≤ hi) :
    mismatch (single p s) (secondStage (truncatingHigh p) s) z lo hi =
    visibleHit p s z lo hi := by
  rw [scalar_eq _ _ hs]
  have h := window (top p s) ((s+s)*2147483648) 1073741824 (by decide) (by omega)
  unfold visibleHit
  by_cases hn : p < 0
  · rw [audit_nonpos (by omega) hs hl]
    unfold single shifted top at *
    simp only [if_pos hn, Int.add_zero, Int.sub_eq_add_neg] at *
    split <;> split <;> split at h <;> omega
  · rw [audit_nonneg (by omega) hs hl]
    unfold single shifted top at *
    simp only [if_neg hn, Int.add_sub_cancel] at *
    split <;> split <;> split at h <;> omega

end RoundAudit

#print axioms RoundAudit.scalar_hit
