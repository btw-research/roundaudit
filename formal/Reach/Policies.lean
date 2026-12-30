import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integer rescaling with a positive even denominator 2b. "single"
means a tie goes to the larger integer. "even" is defined directly by
the quotient and the remainder, including for negative inputs. -/

namespace RoundAudit.Policies

def single (p b : ℤ) := (p+b)/(2*b)

def even (p b : ℤ) :=
  let k := p/(2*b)
  let r := p%(2*b)
  if r < b then k else if r > b then k+1 else k+k%2

def twoStage (p b w : ℤ) := (p+b+(if p < 0 then -w else w))/(2*b)

def output (z a l h : ℤ) := min h (max l (a+z))

theorem split (p b : ℤ) (hb : 0 < b) :
    single p b = p/(2*b) + (if p%(2*b) < b then 0 else 1) := by
  have h := Int.ediv_add_emod p (2*b)
  have a := Int.emod_nonneg p (by omega : 2*b ≠ 0)
  have c := Int.emod_lt_of_pos p (by omega : 0 < 2*b)
  rw [Int.mul_comm] at h
  unfold single
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  split <;> simp only [add_mul, zero_mul, one_mul] <;> omega

theorem period (p b : ℤ) (hb : 0 < b) :
    p%(4*b) = b ↔ p%(2*b) = b ∧ (p/(2*b))%2 = 0 := by
  let k := p/(2*b)
  let r := p%(2*b)
  have a : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have c : r < 2*b := Int.emod_lt_of_pos _ (by omega)
  have de : r+(2*b)*k = p := Int.emod_add_ediv _ _
  have ke : k%2+2*(k/2) = k := Int.emod_add_ediv _ _
  have eq : p = (r+2*b*(k%2)) + 4*b*(k/2) := by
    calc
      p = r+2*b*(k%2+2*(k/2)) := by rw [ke, de]
      _ = _ := by ring
  have re : p%(4*b) = (r+2*b*(k%2))%(4*b) := by
    conv => lhs; rw [eq, Int.add_mul_emod_self_left]
  change p%(4*b) = b ↔ r=b ∧ k%2=0
  rw [re]
  have kc : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases kc with h|h
  · rw [h,mul_zero,add_zero,Int.emod_eq_of_lt a (by omega)]
    simp
  · rw [h,mul_one,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem even_as_single (p b : ℤ) (hb : 0 < b) :
    even p b = single p b - (if p%(4*b) = b then 1 else 0) := by
  simp only [split p b hb, period p b hb]
  dsimp only [even]
  split_ifs <;> omega

/-- At a tie with even lower integer, decrementing the input once
changes single rounding to exactly that lower integer, for scales ≤ 1. -/
theorem pre_adjust (x u b : ℤ) (hb : 0 < b) (hu : 0 < u) (hs : u ≤ 2*b) :
    single ((x - if (x*u)%(4*b)=b then 1 else 0)*u) b = even (x*u) b := by
  by_cases h : (x*u)%(4*b)=b
  · have pair := (period _ _ hb).mp h
    have eq := Int.ediv_add_emod (x*u) (2*b)
    rw [pair.1,Int.mul_comm] at eq
    rw [if_pos h, even_as_single _ _ hb, if_pos h, split (x*u) b hb, pair.1, if_neg (by omega)]
    unfold single
    rw [Int.ediv_eq_iff_of_pos (by omega)]
    simp only [sub_mul,one_mul,add_sub_cancel_right]
    omega
  · rw [if_neg h, sub_zero,even_as_single _ _ hb,if_neg h,sub_zero]

/-- Every odd integer is its own inverse modulo 4. -/
theorem odd_square (u : ℤ) (hu : u%2 = 1) :
    ∃ t : ℤ, u*u = 1+4*t := by
  have h := Int.emod_add_ediv u 2
  rw [hu] at h
  refine ⟨u/2+(u/2)*(u/2), ?_⟩
  calc
    _ = (1+2*(u/2))*(1+2*(u/2)) := by rw [h]
    _ = _ := by ring

theorem cancel_odd (u : ℤ) (hu : u%2 = 1) (n : ℕ) (x : ℤ)
    (h : (2:ℤ)^n ∣ x*u) : (2:ℤ)^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨j,hj⟩ := h
    rw [pow_succ] at hj
    have e : (x*u)%2=0 := Int.emod_eq_zero_of_dvd
      ⟨(2:ℤ)^n*j,by rw [hj]; ring⟩
    rw [Int.mul_emod,hu,mul_one,Int.emod_emod] at e
    obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr e
    have halfway : (2:ℤ)^n ∣ v*u := by
      refine ⟨j, ?_⟩
      rw [hv] at hj
      linarith
    obtain ⟨k,hk⟩ := ih v halfway
    exact ⟨k,by rw [hv,hk,pow_succ]; ring⟩

/-- Transfer the tie test from the large product to a residue on the input. -/
theorem mask_iff (x u b : ℤ) (hb : 0 < b) (hu : u%2 = 1) (pow : ∃ n : ℕ, b=2^n) :
    (x*u)%(4*b) = b ↔ x%(4*b) = b*(u%4) := by
  obtain ⟨t,h⟩ := odd_square u hu
  have a : b%(4*b)=b := Int.emod_eq_of_lt (by omega) (by omega)
  have c : (b*u)%(4*b)=b*(u%4) := by
    rw [mul_comm 4 b, Int.mul_emod_mul_of_pos u 4 hb]
  have test (m k : ℤ) : m%(4*b)=k%(4*b) ↔ 4*b ∣ m-k := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  calc
    _ ↔ (4*b ∣ x*u-b) := by rw [← test, a]
    _ ↔ 4*b ∣ x-b*u := by
      constructor
      · rintro ⟨j, hj⟩
        have e : b ∣ x*u := ⟨1+4*j,by linarith⟩
        have div : b ∣ x := by
          obtain ⟨n,hn⟩ := pow
          rw [hn] at e ⊢
          exact cancel_odd u hu n x e
        obtain ⟨v,hv⟩ := div
        refine ⟨j*u-t*v, ?_⟩
        calc
          x-b*u = (x*u-b)*u - (u*u-1)*x := by ring
          _ = _ := by rw [hj,h,hv]; ring
      · rintro ⟨j,hj⟩
        refine ⟨j*u+t, ?_⟩
        calc
          x*u-b = (x-b*u)*u + (u*u-1)*b := by ring
          _ = _ := by rw [hj,h]; ring
    _ ↔ _ := by rw [← test, c]

theorem emitter (x u b : ℤ) (hb : 0 < b) (hu : 0 < u) (hs : u ≤ 2*b)
    (odd : u%2 = 1) (pow : ∃ n : ℕ, b=2^n) :
    single ((x - if x%(4*b) = b*(u%4) then 1 else 0)*u) b = even (x*u) b := by
  rw [← pre_adjust x u b hb hu hs]
  simp only [mask_iff x u b hb odd pow]

/-- A nonnegative product cannot distinguish the single and even rules
if selected solely because the single and two-stage rules disagree. -/
theorem blind_spot (p b w z l h : ℤ) (hb : 0 < b) (hw : 0 ≤ w)
    (hw' : w < 2*b) (hp : 0 ≤ p)
    (d : output z (single p b) l h ≠ output z (twoStage p b w) l h) :
    output z (even p b) l h = output z (single p b) l h := by
  rw [even_as_single p b hb]
  by_cases hit : p%(4*b)=b
  · have pair := (period _ _ hb).mp hit
    have eq := Int.ediv_add_emod p (2*b)
    rw [pair.1,Int.mul_comm] at eq
    have same : twoStage p b w = single p b := by
      rw [split p b hb, pair.1,if_neg (by omega)]
      unfold twoStage
      rw [if_neg (by omega),Int.ediv_eq_iff_of_pos (by omega),add_mul,one_mul]
      omega
    exact (d (by rw [same])).elim
  · rw [if_neg hit,sub_zero]

/-- The desired codes 0 and 2 at products 2 and 6 rule out every common
nonnegative adjustment to the half-denominator bias. -/
theorem two_products (q b c : ℤ) (hb : 0 < b) (hc : b ≤ c)
    (h : output 0 ((2*q+c)/(2*b)) (-128) 127 = 0) :
    output 0 ((6*q+c)/(2*b)) (-128) 127 ≠ 2 := by
  intro h'
  unfold output at h h'
  have x : (2*q+c)/(2*b) < 1 := by omega
  have y : 2 ≤ (6*q+c)/(2*b) := by omega
  rw [Int.ediv_lt_iff_lt_mul (by omega)] at x
  rw [Int.le_ediv_iff_mul_le (by omega)] at y
  omega

end RoundAudit.Policies
