import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic facts for the CPU experiment. Hardware pairing order
and the parser connecting a model to these integers are outside this proof. -/

namespace RoundAudit.Pairs

def safe (a b : ℤ) := ∀ x y : ℤ, 0 ≤ x → x ≤ 255 → 0 ≤ y → y ≤ 255 →
    -32768 ≤ a*x+b*y ∧ a*x+b*y ≤ 32767

theorem pair_safe_iff (a b : ℤ) (ha : -128 ≤ a ∧ a ≤ 127) (hb : -128 ≤ b ∧ b ≤ 127) :
    safe a b ↔ |a+b| ≤ 128 := by
  constructor
  · intro h
    have both := h 255 255 (by decide) (by decide) (by decide) (by decide)
    rw [abs_le]
    omega
  intro h x y x0 x1 y0 y1
  have p := abs_le.mp h
  have ax := fun (ha : 0 ≤ a) => mul_le_mul_of_nonneg_left x1 ha
  have by' := fun (hb : 0 ≤ b) => mul_le_mul_of_nonneg_left y1 hb
  rcases le_total 0 a with ap|an <;> rcases le_total 0 b with bp|bn
  · have l := mul_nonneg ap x0
    have r := mul_nonneg bp y0
    have := ax ap
    have := by' bp
    omega
  · have l := mul_nonneg ap x0
    have r := mul_nonpos_of_nonpos_of_nonneg bn y0
    have := ax ap
    have := mul_le_mul_of_nonpos_left y1 bn
    omega
  · have l := mul_nonpos_of_nonpos_of_nonneg an x0
    have r := mul_nonneg bp y0
    have := mul_le_mul_of_nonpos_left x1 an
    have := by' bp
    omega
  · have l := mul_nonpos_of_nonpos_of_nonneg an x0
    have r := mul_nonpos_of_nonpos_of_nonneg bn y0
    have := mul_le_mul_of_nonpos_left x1 an
    have := mul_le_mul_of_nonpos_left y1 bn
    omega

theorem offset_recode (x zx w zw : ℤ) :
    (x-zx)*((w+128)-(zw+128)) = (x-zx)*(w-zw) := by ring

theorem two_patches {ι : Type} (ideal actual : ι → ℤ) (a b : ι)
    (eq : ideal a = ideal b) (ne : actual a ≠ actual b) :
    ¬∃ f : ℤ → ℤ, ∀ i, actual i = f (ideal i) := by
  rintro ⟨f,h⟩
  exact ne (by rw [h a,h b,eq])

def closed (s : List ℕ) (w : ℕ) : Prop := ∀ x ∈ s, w ≤ x → x-w ∈ s

/-- A short exclusion list. If a sum is listed, stripping any number
of copies of a permitted weight leaves another listed remainder. -/
theorem peel (s : List ℕ) (w : ℕ) (hc : closed s w) (k n : ℕ)
    (h : w*k+n ∈ s) : n ∈ s := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    rw [Nat.mul_succ] at h
    have eq : w*k+n = w*k+w+n-w := by omega
    rw [eq]
    exact hc _ h (by omega)

def sat16 (x : ℤ) := min 32767 (max (-32768) x)
def ideal3 (x : ℤ × ℤ × ℤ) := 127*(x.1+x.2.1+x.2.2)
def paired3 (x : ℤ × ℤ × ℤ) :=
  (sat16 (127*x.1+127*x.2.1) + 127*x.2.2 + 128) / 256

/-- With only the first pair, clamping sees the sum alone. Fixed
zero-point offsets before and after that clamp can be absorbed in f. -/
theorem one_pair (a b bias : ℤ) (post : ℤ → ℤ) :
    ∃ f : ℤ → ℤ, ∀ x y, post (sat16 (a*x+b*y)) = f (a*x+b*y+bias) := by
  exact ⟨fun z => post (sat16 (z-bias)),fun x y => by simp⟩

/-- Three unsigned inputs suffice. Neither mathematical result nor
either saturated result lies at a half tie, so the addition of 128
and the final division realize nearest rounding on these two probes. -/
theorem three_inputs :
    ideal3 (255,255,0) = 64770 ∧ ideal3 (255,0,255) = 64770 ∧
    paired3 (255,255,0) = 128 ∧ paired3 (255,0,255) = 253 ∧
    (64770:ℤ) % 256 ≠ 128 ∧ (32767:ℤ) % 256 ≠ 128 := by decide

theorem no_scalar_repair :
    ¬∃ f : ℤ → ℤ, ∀ x : ℤ × ℤ × ℤ,
      (0 ≤ x.1 ∧ x.1 ≤ 255 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 255 ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ 255) →
      paired3 x = f (ideal3 x) := by
  rintro ⟨f,h⟩
  have a := h (255,255,0) (by decide)
  have b := h (255,0,255) (by decide)
  obtain ⟨l,r,e,d,_⟩ := three_inputs
  rw [l,e] at a
  rw [r,d] at b
  omega

end RoundAudit.Pairs
