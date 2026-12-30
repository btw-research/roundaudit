import Count
import Kernel

/-!
# End-to-end integer theorem for a clamped interval

For every positive integer multiplier q and half-divisor s, we count
exactly the accumulators in [x,x+n) where the two reference operations
with a common output offset and saturation disagree. This includes intervals
crossing zero, a constant clamp, and the empty interval. For a positive
right shift r use s = 2^(r-1).

This theorem concerns mathematical integers. Compiler behavior and
machine overflow bounds are outside its scope.
-/
namespace RoundAudit
open Floors

theorem sum_inside (n left right : Nat) (hr : right ≤ n) (f : Nat → Nat) :
    sum n (fun i => if left ≤ i ∧ i < right then f i else 0) =
    sum (right-left) (fun i => f (left+i)) := by
  by_cases he : right ≤ left
  · rw [show right-left = 0 by omega, show sum 0 (fun i => f (left+i)) = 0 by rfl]
    have hz : sum n (fun _ => 0) = 0 := by simp [sum_const]
    refine Eq.trans ?_ hz
    apply congr_sum
    intro i _
    rw [if_neg (by omega)]
  · let g := fun i => if left ≤ i ∧ i < right then f i else 0
    have lower : sum left g = 0 := by
      refine Eq.trans (b := sum left (fun _ => 0)) ?_ ?_
      · apply congr_sum
        intro i hi
        dsimp [g]
        rw [if_neg (by omega)]
      · simp [sum_const]
    have upper : sum (n-right) (fun i => g (right+i)) = 0 := by
      refine Eq.trans (b := sum (n-right) (fun _ => 0)) ?_ ?_
      · apply congr_sum
        intro i _
        dsimp [g]
        rw [if_neg (by omega)]
      · simp [sum_const]
    have mid : sum (right-left) (fun i => g (left+i)) =
        sum (right-left) (fun i => f (left+i)) := by
      apply congr_sum
      intro i hi
      dsimp [g]
      rw [if_pos (by omega)]
    change sum n g = _
    calc
      _ = sum (right + (n-right)) g := by rw [Nat.add_sub_of_le hr]
      _ = sum right g := by rw [sum_append, upper, Nat.add_zero]
      _ = sum (left + (right-left)) g := by rw [Nat.add_sub_of_le (by omega : left ≤ right)]
      _ = _ := by rw [sum_append, lower, Nat.zero_add, mid]

def modulus (s : Nat) : Nat := (s+s)*2147483648

def cut (n : Nat) (base : Int) (q d : Nat) (level : Int) : Nat :=
  min n (-( (base-level*d)/(q:Int) )).toNat

theorem cut_le {n i : Nat} {q d : Nat} (base level : Int) (hi : i < n)
    (hq : 0 < q) (hd : 0 < d) :
    cut n base q d level ≤ i ↔ level ≤ (base+(i:Int)*q)/(d:Int) := by
  have hp : (q:Int) > 0 := by omega
  have hv : (d:Int) > 0 := by omega
  unfold cut
  rw [Int.le_ediv_iff_mul_le hv]
  have h := Int.le_ediv_iff_mul_le (a := -(i:Int)) (b := base-level*d) hp
  rw [Int.neg_mul] at h
  omega

theorem top_in_half (x : Int) (q s n i : Nat) (hq : 0 < q)
    (hsign : 0 ≤ x ∨ x + n ≤ 0) (hi : i < n) :
    top ((x+i)*q) s = top (x*q) s + (i:Int)*q := by
  have hp : (q:Int) > 0 := by omega
  unfold top
  rcases hsign with h|h
  · have h1 := Int.mul_nonneg h (Int.le_of_lt hp)
    have h2 := Int.mul_nonneg (show 0 ≤ x + i by omega) (Int.le_of_lt hp)
    rw [if_neg (by omega : ¬ (x+i)*(q:Int) < 0), if_neg (by omega : ¬ x*(q:Int) < 0),
        Int.add_mul]
    omega
  · have h1 := Int.mul_neg_of_neg_of_pos (show x < 0 by omega) hp
    have h2 := Int.mul_neg_of_neg_of_pos (show x + i < 0 by omega) hp
    rw [if_pos h2, if_pos h1, Int.add_mul]
    omega

def scalarMismatch (x : Int) (q s : Nat) (z lo hi : Int) : Nat :=
  (mismatch (single (x*q) s) (secondStage (truncatingHigh (x*q)) s) z lo hi).toNat

def residue (base : Int) (d : Nat) : Nat := (base%(d:Int)).toNat

theorem residue_shift (base : Int) (d q start i : Nat) (hd : 0 < d) :
    (((i*q + residue (base+(start:Int)*q) d)%d : Nat):Int) =
      (base + ((start+i:Nat):Int)*q) % (d:Int) := by
  have h : (d:Int) ≠ 0 := by omega
  unfold residue
  rw [Int.ofNat_emod, Int.natCast_add, Int.natCast_mul,
      Int.toNat_of_nonneg (Int.emod_nonneg _ h), Int.add_emod_emod,
      Int.natCast_add, Int.add_mul]
  congr 1
  omega

def half (n : Nat) (base : Int) (q d : Nat) (z lo hi : Int) : Nat :=
  let left := cut n base q d (lo-z+1)
  let right := cut n base q d (hi-z+1)
  count (right-left) d q (residue (base+(left:Int)*q) d) 1073741824

theorem half_correct (n : Nat) (x : Int) (q s : Nat) (z lo hi : Int)
    (hq : 0 < q) (hs : 0 < s) (hl : lo ≤ hi) (hsign : 0 ≤ x ∨ x+n ≤ 0) :
    half n (top (x*q) s) q (modulus s) z lo hi =
      sum n (fun i => scalarMismatch (x+i) q s z lo hi) := by
  let d := modulus s
  have hw : 1073741824 ≤ d := by unfold d modulus; omega
  have hd : 0 < d := by omega
  let base := top (x*q) s
  let l := cut n base q d (lo-z+1)
  let u := cut n base q d (hi-z+1)
  have hu : u ≤ n := Nat.min_le_left _ _
  have hD : ((s:Int)+s)*2147483648 = (d:Int) := by
    unfold d modulus
    rw [Int.natCast_mul, Int.natCast_add]
    rfl
  let flag := fun i : Nat => if (base+(i:Int)*q)%(d:Int) < 1073741824 then 1 else 0
  symm
  calc
    _ = sum n (fun i => if l ≤ i ∧ i < u then flag i else 0) := by
      apply congr_sum
      intro i hi'
      have h1 : l ≤ i ↔ lo-z+1 ≤ (base+(i:Int)*q)/(d:Int) := cut_le _ _ hi' hq hd
      have h2 : u ≤ i ↔ hi-z+1 ≤ (base+(i:Int)*q)/(d:Int) := cut_le _ _ hi' hq hd
      unfold scalarMismatch
      rw [scalar_hit _ _ _ _ _ (by omega) hl]
      unfold visibleHit
      rw [top_in_half x q s n i hq hsign hi', hD]
      change (if lo < (base+(i:Int)*q)/(d:Int)+z ∧ (base+(i:Int)*q)/(d:Int)+z ≤ hi ∧
                 (base+(i:Int)*q)%(d:Int) < 1073741824 then (1:Int) else 0).toNat =
             if l ≤ i ∧ i < u then flag i else 0
      unfold flag
      split <;> split <;> try split
      all_goals omega
    _ = sum (u-l) (fun i => flag (l+i)) := sum_inside n l u hu flag
    _ = _ := by
      change _ = count (u-l) d q (residue (base+(l:Int)*q) d) 1073741824
      rw [count_correct _ _ _ _ _ hd hw]
      apply congr_sum
      intro i _
      have h := residue_shift base d q l i hd
      unfold flag hit
      split <;> split <;> omega

def totalCount (n : Nat) (x : Int) (q s : Nat) (z lo hi : Int) : Nat :=
  let neg := min n (-x).toNat
  half neg (top (x*q) s) q (modulus s) z lo hi +
    half (n-neg) (top ((x+neg)*q) s) q (modulus s) z lo hi

theorem exact_count (n : Nat) (x : Int) (q s : Nat) (z lo hi : Int)
    (hq : 0 < q) (hs : 0 < s) (hl : lo ≤ hi) :
    totalCount n x q s z lo hi = sum n (fun i => scalarMismatch (x+i) q s z lo hi) := by
  let neg := min n (-x).toNat
  have h1 : 0 ≤ x ∨ x + neg ≤ 0 := by unfold neg; omega
  have h2 : 0 ≤ x+neg ∨ x + neg + ↑(n-neg) ≤ 0 := by unfold neg; omega
  have he : neg+(n-neg) = n := by unfold neg; omega
  dsimp only [totalCount]
  rw [half_correct neg x q s z lo hi hq hs hl h1,
      half_correct (n-neg) (x+neg) q s z lo hi hq hs hl h2]
  have right := sum_append neg (n-neg) (fun i => scalarMismatch (x+i) q s z lo hi)
  rw [he] at right
  rw [right]
  congr 1
  apply congr_sum
  intro i _
  rw [Int.natCast_add, Int.add_assoc]

end RoundAudit

#print axioms RoundAudit.exact_count
