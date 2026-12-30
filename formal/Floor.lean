import Std

/-!
# A Euclidean algorithm for a sum of floors

All arithmetic in this file is over natural numbers without machine overflow.
The two key operations are extracting whole multiples of the modulus and
counting a lattice region by the other axis. We use a local finite sum so
the proof needs only the standard Lean distribution.
-/

namespace RoundAudit.Floors

def sum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | i+1 => sum i f + f i

theorem congr_sum {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, h n (by omega), ih (fun i hi => h i (by omega))]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_const (n a : Nat) : sum n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih, Nat.succ_mul]

theorem sum_first (n : Nat) (f : Nat → Nat) :
    sum (n+1) f = f 0 + sum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih, sum]
    omega

theorem reverse_sum (n : Nat) (f : Nat → Nat) :
    sum n (fun i => f (n-1-i)) = sum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_first]
    conv => rhs; rw [sum]
    have he : sum n (fun i => f (n+1-1-(i+1))) = sum n f := by
      refine Eq.trans ?_ ih
      apply congr_sum
      intro i _
      congr 1
      omega
    rw [he]
    simp [Nat.add_comm]

theorem sum_swap (n t : Nat) (f : Nat → Nat → Nat) :
    sum n (fun i => sum t (f i)) = sum t (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp [sum, sum_const]
  | succ n ih =>
    simp only [sum, ih]
    exact (sum_add t (fun j => sum n (fun i => f i j)) (f n)).symm

theorem initial (n y : Nat) :
    sum n (fun i => if i < y then 1 else 0) = min n y := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih]; split <;> omega

theorem strip (m n x : Nat) (hm : 0 < m) (hx : x/m ≤ n) :
    sum n (fun i => if (i+1)*m ≤ x then 1 else 0) = x/m := by
  calc
    _ = sum n (fun i => if i < x/m then 1 else 0) := by
      apply congr_sum
      intro i _
      simp only [← Nat.le_div_iff_mul_le hm]
      rfl
    _ = _ := by rw [initial]; omega

def area (n m a b : Nat) : Nat := sum n (fun i => (i*a+b)/m)

theorem transpose (n m a b t r : Nat) (hm : 0 < m) (ha : 0 < a)
    (hb : b < m) (ht : n*a+b = t*m+r) (hr : r < m) :
    area n m a b = area t a m r := by
  have h1 (i : Nat) (hi : i < n) : (i*a+b)/m ≤ t := by
    have hu := Nat.mul_le_mul_right a (show i ≤ n by omega)
    have hh : (i*a+b)/m < t+1 := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul]
      omega
    omega
  have h2 (j : Nat) (hj : j < t) : (j*m+r)/a ≤ n := by
    have hu := Nat.mul_le_mul_right m (show j+1 ≤ t by omega)
    rw [Nat.succ_mul] at hu
    have hh : (j*m+r)/a < n+1 := by
      rw [Nat.div_lt_iff_lt_mul ha, Nat.succ_mul]
      omega
    omega
  have cell (j i : Nat) (hj : j < t) (hi : i < n) :
      (t-1-j+1)*m ≤ (n-1-i)*a+b ↔ (i+1)*a ≤ j*m+r := by
    have v : (n-1-i)*a + (i+1)*a = n*a := by
      rw [← Nat.add_mul]; congr 1; omega
    have w : (t-1-j+1)*m + j*m = t*m := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  unfold area
  calc
    _ = sum n (fun i => sum t (fun j => if (j+1)*m ≤ i*a+b then 1 else 0)) := by
      exact congr_sum (fun i hi => (strip m t _ hm (h1 i hi)).symm)
    _ = sum t (fun j => sum n (fun i => if (j+1)*m ≤ i*a+b then 1 else 0)) :=
      sum_swap n t (fun i j => if (j+1)*m ≤ i*a+b then 1 else 0)
    _ = _ := by
      rw [← reverse_sum t (fun j => sum n (fun i => if (j+1)*m ≤ i*a+b then 1 else 0))]
      apply congr_sum
      intro j hj
      rw [← reverse_sum n (fun i => if (t-1-j+1)*m ≤ i*a+b then 1 else 0),
          ← strip a n _ ha (h2 j hj)]
      apply congr_sum
      intro i hi
      simp only [cell j i hj hi]

theorem triangle (n c : Nat) :
    sum n (fun i => i*c) = (n*(n-1)/2)*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih, ← Nat.add_mul]
    have h : (n+1)*(n+1-1) = n*(n-1)+n*2 := by
      cases n with
      | zero => decide
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ, Nat.mul_two]
        omega
    rw [h, Nat.add_mul_div_right _ _ (by decide)]

def whole (n m a b : Nat) : Nat := (n*(n-1)/2)*(a/m) + n*(b/m)

theorem peel (n m a b : Nat) (hm : 0 < m) :
    area n m a b = whole n m a b + area n m (a%m) (b%m) := by
  unfold area whole
  calc
    _ = sum n (fun i => (i*(a/m)+b/m) + (i*(a%m)+b%m)/m) := by
      apply congr_sum
      intro i _
      have h : i*a+b = (i*(a%m)+b%m)+(i*(a/m)+b/m)*m := by
        have h1 := congrArg (fun x => i*x) (Nat.mod_add_div a m)
        dsimp at h1
        rw [Nat.mul_add, Nat.mul_comm m (a/m), ← Nat.mul_assoc] at h1
        have h2 := Nat.mod_add_div b m
        rw [Nat.mul_comm m (b/m)] at h2
        rw [Nat.add_mul]
        omega
      rw [h, Nat.add_mul_div_right _ _ hm, Nat.add_comm]
    _ = _ := by rw [sum_add, sum_add, triangle, sum_const]

theorem too_small (n m a b : Nat) (h : n*a+b < m) : area n m a b = 0 := by
  have hz : sum n (fun _ => 0) = 0 := by simp [sum_const]
  unfold area
  refine Eq.trans ?_ hz
  apply congr_sum
  intro i hi
  apply Nat.div_eq_of_lt
  have := Nat.mul_le_mul_right a (show i ≤ n by omega)
  omega

def fast (n m a b : Nat) : Nat :=
  if _hm : m = 0 then 0 else
  let top := n*(a%m)+b%m
  if top < m then whole n m a b
  else whole n m a b + fast (top/m) (a%m) m (top%m)
termination_by m
decreasing_by exact Nat.mod_lt a (by omega)

theorem fast_correct (n m a b : Nat) (hm : 0 < m) :
    fast n m a b = area n m a b := by
  rw [fast, dif_neg (by omega : m ≠ 0), peel n m a b hm]
  let top := n*(a%m)+b%m
  change (if top < m then _ else _) = _
  split
  · next hh => rw [too_small _ _ _ _ hh, Nat.add_zero]
  · next hh =>
    have hb := Nat.mod_lt b hm
    have ha : 0 < a%m := by
      by_cases he : a%m = 0
      · simp [top, he, hb] at hh
      · omega
    have he : top = top/m*m + top%m := by
      rw [Nat.mul_comm (top/m), Nat.div_add_mod]
    rw [transpose n m (a%m) (b%m) _ _ hm ha hb he (Nat.mod_lt _ hm),
        fast_correct _ _ _ _ ha]
termination_by m
decreasing_by exact Nat.mod_lt a hm

end RoundAudit.Floors

#print axioms RoundAudit.Floors.fast_correct
