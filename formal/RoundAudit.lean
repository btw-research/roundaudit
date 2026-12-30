import Audit
import Endpoints

namespace RoundAudit

/-- An exact left shift has the same real rounding boundary as the single
operation. For shift l in 0..30 take k=2^l and h=2^(30-l). -/
theorem left_eq (p k h : Int) (hk : k > 0) (hh : k*h = 1073741824) :
    truncatingHigh (k*p) = (p+h)/(h+h) := by
  have hd : k*(h+h) = 2147483648 := by rw [Int.mul_add]; omega
  rw [high_eq]
  unfold high
  rw [← hh, ← hd, ← Int.mul_add, Int.mul_ediv_mul_of_pos _ _ hk]

theorem zero_eq (s : Int) (hs : 1 ≤ s) :
    single 0 s = secondStage (truncatingHigh 0) s := by
  rw [scalar_eq _ _ hs, legacy_nonneg (by decide) hs]
  unfold single shifted
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]

/-- Count disagreements in an inclusive interval for Q31 parameters. Inputs
must obey the domain of the scalar integer operations. A reversed interval
denotes an empty set in this mathematical wrapper. -/
def auditCount (q : Nat) (shift z lo hi first last : Int) : Nat :=
  if q = 0 ∨ shift ≥ 0 then 0 else
    totalCount (last+1-first).toNat first q (2^(-shift-1).toNat) z lo hi

theorem audit_right (q : Nat) (shift z lo hi first last : Int)
    (hq : 0 < q) (hr : shift < 0) (hl : lo ≤ hi) :
    auditCount q shift z lo hi first last =
      Floors.sum (last+1-first).toNat
        (fun i => scalarMismatch (first+i) q (2^(-shift-1).toNat) z lo hi) := by
  rw [auditCount, if_neg (by omega)]
  exact exact_count _ _ _ _ _ _ _ hq (Nat.pow_pos (by decide)) hl

end RoundAudit

#print axioms RoundAudit.audit_right
#print axioms RoundAudit.left_eq
#print axioms RoundAudit.zero_eq
