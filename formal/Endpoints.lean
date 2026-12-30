import Std

/-!
# Find the first visit to a residue interval covering at least half a circle

In the normal Q31 range, each plateau has at most one candidate. Its
overshoot progresses by a fixed residue step. The next two lemmas certify
the direct quotient formulas for finding the first hit in either
direction. The hypotheses are independent of word width.
-/

namespace RoundAudit

def FirstHit (q w x step t : Int) : Prop :=
  0 ≤ t ∧ (x + t * step) % q < w ∧
    ∀ i : Int, 0 ≤ i → i < t → w ≤ (x + i * step) % q

theorem advance {q w x a : Int} (_hq : 0 < q) (hw : w ≤ x) (hx : x < q)
    (ha : 0 < a) (hshort : a ≤ w) :
    FirstHit q w x a (1 + (q-1-x)/a) := by
  let k := (q-1-x)/a
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) (by omega)
  have he : (q-1-x)/a = k := rfl
  have h := (Int.ediv_eq_iff_of_pos ha).mp he
  change FirstHit q w x a (1+k)
  refine ⟨by omega, ?_, ?_⟩
  · rw [Int.add_mul, Int.one_mul]
    have hl : 0 ≤ x + (a+k*a) - q := by omega
    have hu : x + (a+k*a) - q < q := by omega
    have hm := Int.emod_eq_of_lt hl hu
    rw [← Int.add_emod_self (a := x + (a+k*a) - q) (b := q), Int.sub_add_cancel] at hm
    omega
  · intro i hi hil
    have hz := Int.mul_nonneg hi (Int.le_of_lt ha)
    have hle := Int.mul_le_mul_of_nonneg_right (show i ≤ k by omega) (Int.le_of_lt ha)
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem retreat {q w x a : Int} (_hq : 0 < q) (hw : w ≤ x) (hx : x < q)
    (ha : 0 < a) (hshort : a ≤ w) :
    FirstHit q w x (-a) (1 + (x-w)/a) := by
  let k := (x-w)/a
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) (by omega)
  have he : (x-w)/a = k := rfl
  have h := (Int.ediv_eq_iff_of_pos ha).mp he
  change FirstHit q w x (-a) (1+k)
  refine ⟨by omega, ?_, ?_⟩
  · rw [Int.mul_neg, Int.add_mul, Int.one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · intro i hi hil
    have hz := Int.mul_nonneg hi (Int.le_of_lt ha)
    have hle := Int.mul_le_mul_of_nonneg_right (show i ≤ k by omega) (Int.le_of_lt ha)
    rw [Int.mul_neg, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

def skip (q w x step : Int) : Int :=
  if x < w then 0
  else if step ≤ q/2 then 1 + (q-1-x)/step
  else 1 + (x-w)/(q-step)

theorem skip_is_first {q w x step : Int} (hx : 0 ≤ x) (hxi : x < q)
    (hw : q ≤ w+w) (hs : 0 < step) (hsq : step < q) :
    FirstHit q w x step (skip q w x step) := by
  unfold skip
  split
  · unfold FirstHit
    rw [Int.zero_mul, Int.add_zero, Int.emod_eq_of_lt hx hxi]
    exact ⟨by omega, by omega, fun i hi hlt => by omega⟩
  · split
    · exact advance (by omega) (by omega) hxi hs (by omega)
    · have h := retreat (w:=w) (a:=q-step) (by omega) (by omega) hxi (by omega) (by omega)
      have same (i : Int) : (x+i*step)%q = (x+i*(-(q-step)))%q := by
        calc
          _ = (x+i*(-(q-step)) + i*q)%q := by
            rw [Int.mul_neg, Int.mul_sub]
            congr 1
            omega
          _ = _ := Int.add_mul_emod_self
      unfold FirstHit at *
      simp only [same]
      exact h

end RoundAudit

#print axioms RoundAudit.skip_is_first
