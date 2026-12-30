import Std

/-!
# When a second rounding changes a clamped integer output

This file concerns the mathematical integer formulas for a nonnegative Q31
multiplier and an extra right shift r ≥ 1. Write s = 2^(r-1). The proof
works for every integer s ≥ 1. All divisions are Euclidean with positive
divisors. No assumption about the distribution of inputs is needed.
-/
namespace RoundAudit

def high (p : Int) : Int := (p + 1073741824) / 2147483648

def single (p s : Int) : Int :=
  (p + s * 2147483648) / ((s+s) * 2147483648)

def legacy (p s : Int) : Int :=
  (high p + s - (if high p < 0 then 1 else 0)) / (s+s)

def shifted (p s delta : Int) : Int :=
  (p + s * 2147483648 + delta) / ((s+s) * 2147483648)

theorem chain (a b c : Int) (hb : b > 0) (hc : c > 0) :
    a / b / c = a / (c * b) := by
  have key (t : Int) : t ≤ a / b / c ↔ t ≤ a / (c*b) := by
    rw [Int.le_ediv_iff_mul_le hc, Int.le_ediv_iff_mul_le hb,
        Int.le_ediv_iff_mul_le (Int.mul_pos hc hb), Int.mul_assoc]
  exact Int.le_antisymm ((key _).mp (Int.le_refl _)) ((key _).mpr (Int.le_refl _))

theorem merge (p s t : Int) (hs : s ≥ 1) :
    (high p + t) / (s+s) =
      (p + 1073741824 + t * 2147483648) / ((s+s)*2147483648) := by
  unfold high
  rw [← Int.add_mul_ediv_right _ _ (by decide : (2147483648 : Int) ≠ 0),
      chain _ _ _ (by decide) (by omega)]

theorem legacy_nonneg {p s : Int} (hp : p ≥ 0) (hs : s ≥ 1) :
    legacy p s = shifted p s 1073741824 := by
  have h : high p ≥ 0 := Int.ediv_nonneg (by omega) (by decide)
  unfold legacy shifted
  rw [if_neg (by omega : ¬ high p < 0), Int.sub_zero, merge _ _ _ hs]
  congr 1
  omega

theorem legacy_nonpos {p s : Int} (hp : p ≤ 0) (hs : s ≥ 1) :
    legacy p s = shifted p s (-1073741824) := by
  have h : high p ≤ 0 := by
    have t : high p < 1 :=
      Int.ediv_lt_of_lt_mul (by decide) (by omega)
    omega
  have adjust : legacy p s = (high p + (s-1)) / (s+s) := by
    unfold legacy
    split
    · rw [Int.add_sub_assoc]
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  unfold shifted
  rw [adjust, merge _ _ _ hs]
  congr 1
  omega

theorem close {a b d : Int} (hd : d > 0) (hab : a ≤ b) (hba : b ≤ a+d) :
    a/d ≤ b/d ∧ b/d ≤ a/d + 1 := by
  refine ⟨Int.ediv_le_ediv hd hab, ?_⟩
  have h := Int.ediv_le_ediv hd hba
  have k := Int.add_mul_ediv_right a 1 (by omega : d ≠ 0)
  rw [Int.one_mul] at k
  rw [k] at h
  exact h

def sat (v lo hi : Int) : Int := min hi (max lo v)

def mismatch (a b z lo hi : Int) : Int :=
  if sat (a+z) lo hi = sat (b+z) lo hi then 0 else 1

/-- Inside the effective output range we can sum the signed difference.
Outside it both values saturate together. -/
theorem clamp {a b z lo hi : Int} (h : a ≤ b ∧ b ≤ a+1) (hl : lo ≤ hi) :
    mismatch a b z lo hi =
      if lo < b + z ∧ b + z ≤ hi then b-a else 0 := by
  unfold mismatch sat
  split <;> split <;> omega

theorem audit_nonneg {p s z lo hi : Int} (hp : p ≥ 0) (hs : s ≥ 1) (hl : lo ≤ hi) :
    mismatch (single p s) (legacy p s) z lo hi =
      if lo < shifted p s 1073741824 + z ∧ shifted p s 1073741824 + z ≤ hi
      then shifted p s 1073741824 - single p s else 0 := by
  rw [legacy_nonneg hp hs]
  apply clamp _ hl
  unfold single shifted
  apply close <;> omega

theorem audit_nonpos {p s z lo hi : Int} (hp : p ≤ 0) (hs : s ≥ 1) (hl : lo ≤ hi) :
    mismatch (single p s) (legacy p s) z lo hi =
      if lo < single p s + z ∧ single p s + z ≤ hi
      then single p s - shifted p s (-1073741824) else 0 := by
  rw [legacy_nonpos hp hs]
  have swap (a b : Int) : mismatch a b z lo hi = mismatch b a z lo hi := by
    unfold mismatch
    split <;> split <;> omega
  rw [swap]
  apply clamp _ hl
  unfold single shifted
  apply close <;> omega

end RoundAudit

#print axioms RoundAudit.audit_nonneg
#print axioms RoundAudit.audit_nonpos
