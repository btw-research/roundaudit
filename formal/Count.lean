import Floor

/-!
# The number of visits to a modular window on an arithmetic progression

On either clipped half of an audit the upper numerator has a fixed bias.
Subtract its starting multiple of the modulus. If the lower numerator
crosses the origin we add one modulus to it and restore one per term.
-/

namespace RoundAudit.Floors

def hit (x m w : Nat) : Nat := if x%m < w then 1 else 0

def borrow (b w : Nat) : Nat := if b < w then 1 else 0

def lower (m b w : Nat) : Nat := if b < w then b+m-w else b-w

theorem shifted_count (x m w : Nat) (hm : 0 < m) (hw : w ≤ m) :
    hit x m w + (x+m-w)/m = x/m + 1 := by
  have r := Nat.mod_lt x hm
  have v := Nat.div_add_mod x m
  rw [Nat.mul_comm m (x/m)] at v
  unfold hit
  split
  · have h : (x+m-w)/m = x/m := by
      rw [Nat.div_eq_iff hm]
      omega
    omega
  · have h : (x+m-w)/m = x/m+1 := by
      rw [Nat.div_eq_iff hm, Nat.succ_mul]
      omega
    omega

theorem one_count (i m a b w : Nat) (hm : 0 < m) (hw : w ≤ m) :
    hit (i*a+b) m w + (i*a+lower m b w)/m = (i*a+b)/m + borrow b w := by
  have h := shifted_count (i*a+b) m w hm hw
  unfold lower borrow
  by_cases hn : b < w
  · simp only [if_pos hn]
    rw [show i*a+(b+m-w) = i*a+b+m-w by omega]
    exact h
  · simp only [if_neg hn]
    rw [show i*a+b+m-w = (i*a+(b-w))+m by omega, Nat.add_div_right _ hm] at h
    omega

def count (n m a b w : Nat) : Nat :=
  fast n m a b + n * borrow b w - fast n m a (lower m b w)

theorem count_correct (n m a b w : Nat) (hm : 0 < m) (hw : w ≤ m) :
    count n m a b w = sum n (fun i => hit (i*a+b) m w) := by
  have h := congr_sum (n:=n) (fun i _ => one_count i m a b w hm hw)
  rw [sum_add, sum_add n (fun i => (i*a+b)/m), sum_const] at h
  unfold count
  rw [fast_correct _ _ _ _ hm, fast_correct _ _ _ _ hm]
  unfold area
  omega

/-- Independent of the interval length, rank selection may split any prefix.
This gives the invariant for binary search over successive subintervals. -/
theorem sum_append (n k : Nat) (f : Nat → Nat) :
    sum (n+k) f = sum n f + sum k (fun i => f (n+i)) := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [Nat.add_succ, sum, ih]
    conv => rhs; rw [sum]
    omega

theorem count_split (n k m a b w : Nat) (hm : 0 < m) (hw : w ≤ m) :
    count (n+k) m a b w =
    count n m a b w + count k m a ((n*a+b)%m) w := by
  rw [count_correct _ _ _ _ _ hm hw, count_correct _ _ _ _ _ hm hw,
      count_correct _ _ _ _ _ hm hw, sum_append]
  congr 1
  apply congr_sum
  intro i _
  have h : (n+i)*a+b = i*a+(n*a+b) := by rw [Nat.add_mul]; omega
  unfold hit
  rw [h, Nat.add_mod_mod]

/-- A reachable residue class advances by a multiple of the scalar
slope. Reduce that slope before the floor recurrence. -/
theorem stride (n m q step b w : Nat) (hm : 0 < m) (hw : w ≤ m) :
    count n m ((q*step)%m) (b%m) w =
      sum n (fun i => hit (i*(q*step)+b) m w) := by
  rw [count_correct _ _ _ _ _ hm hw]
  apply congr_sum
  intro i _
  unfold hit
  rw [Nat.add_mod_mod]
  have eq : (i * (q*step % m) + b) % m = (i * (q*step)+b)%m := by
    rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  rw [eq]

end RoundAudit.Floors

#print axioms RoundAudit.Floors.count_correct
#print axioms RoundAudit.Floors.count_split
