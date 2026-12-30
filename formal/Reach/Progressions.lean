import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Exact support of a bounded sum with one frequent coefficient.

Indices distinguish repeated weights. Other than the m-valued pivot, no
multiplicity assumption is needed. In particular a clipped or fixed coordinate
can contribute just a few items, or none at all.
-/

namespace RoundAudit.Support

open Finset

/-- Among at least m items there is a nonempty block of size at most m
whose weight vanishes modulo m. We do not prescribe the order. -/
theorem small_block (s : Finset ℕ) (w : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hc : m ≤ s.card) :
    ∃ b ⊆ s, b.Nonempty ∧ b.card ≤ m ∧ b.sum w ≡ 0 [MOD m] := by
  let e := s.orderEmbOfFin rfl
  let f (n : ℕ) := if h : n < s.card then e ⟨n, h⟩ else 0
  let part (k : Fin (m+1)) := (range k.val).image f
  have inside (k : Fin (m+1)) : part k ⊆ s := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hjk := mem_range.mp hj
    have hjs : j < s.card := by omega
    dsimp [f]
    rw [dif_pos hjs]
    exact orderEmbOfFin_mem s rfl _
  have size (k : Fin (m+1)) : (part k).card = k.val := by
    have he : Set.InjOn f ↑(range k.val) := by
      intro i hi j hj hij
      have hil := mem_range.mp hi
      have hjl := mem_range.mp hj
      have his : i < s.card := by omega
      have hjs : j < s.card := by omega
      dsimp [f] at hij
      rw [dif_pos his, dif_pos hjs] at hij
      exact congrArg Fin.val (e.injective hij)
    exact (card_image_iff.mpr he).trans (card_range k.val)
  let bucket (k : Fin (m+1)) : Fin m :=
    ⟨(part k).sum w % m, Nat.mod_lt _ hm⟩
  have step (i j : Fin (m+1)) (h : i < j) (he : bucket i = bucket j) :
      ∃ b ⊆ s, b.Nonempty ∧ b.card ≤ m ∧ b.sum w ≡ 0 [MOD m] := by
    have hij : i.val < j.val := h
    have hsub : part i ⊆ part j :=
      image_mono f (range_mono (le_of_lt hij))
    refine ⟨part j \ part i, Subset.trans sdiff_subset (inside j), ?_, ?_, ?_⟩
    · have a := card_sdiff_add_card_eq_card hsub
      rw [size, size] at a
      exact card_pos.mp (by omega)
    · have a := card_sdiff_add_card_eq_card hsub
      rw [size, size] at a
      omega
    · have hh : (part i).sum w ≡ (part j).sum w [MOD m] := congrArg Fin.val he
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.rfl (a := (part i).sum w))
      rw [sum_sdiff hsub, zero_add]
      exact hh.symm
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  rcases lt_or_gt_of_ne ne with hij | hij
  · exact step i j hij he
  · exact step j i hij he.symm

def Realizes (s : Finset ℕ) (w : ℕ → ℕ) (m cap x : ℕ) : Prop :=
  ∃ u ⊆ s, ∃ k ≤ cap, u.sum w + k*m = x

theorem top_up {s u : Finset ℕ} {w : ℕ → ℕ} {m cap x : ℕ}
    (hm : 0 < m) (hu : u ⊆ s) (h : u.sum w ≤ x)
    (ht : x ≤ u.sum w + cap*m) (he : u.sum w ≡ x [MOD m]) :
    Realizes s w m cap x := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' h).mp he
  rw [Nat.mul_comm] at hk
  refine ⟨u, hu, k, (Nat.mul_le_mul_right_iff hm).mp ?_, by omega⟩
  omega

/-- Every residue modulo m forms one interval in units of m. A sufficient
capacity for m is the largest other weight minus one. -/
theorem between {s u v : Finset ℕ} {w : ℕ → ℕ} {m cap x : ℕ}
    (hm : 0 < m) (hw : ∀ i ∈ s, w i ≤ cap+1)
    (hu : u ⊆ s) (low : u.sum w ≤ x) (lu : u.sum w ≡ x [MOD m])
    (hv : v ⊆ s) (high : x ≤ v.sum w + cap*m) (lv : v.sum w ≡ x [MOD m]) :
    Realizes s w m cap x := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases h : v.sum w ≤ x
    · exact top_up hm hv h high lv
    have gap : x + m ≤ v.sum w := by
      by_contra! hf
      exact h (lv.le_of_lt_add hf)
    by_cases short : v.card < m
    · have bound : v.sum w ≤ m*(cap+1) := by
        calc
          _ ≤ ∑ _i ∈ v, (cap+1) := sum_le_sum fun i hi => hw i (hv hi)
          _ = v.card * (cap+1) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ short.le
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m cap] at bound
      exact top_up hm hu low (by omega) lu
    obtain ⟨b, hb, hn, hc, hz⟩ := small_block v w m hm (le_of_not_gt short)
    have sum_bound : b.sum w ≤ m*(cap+1) := by
      calc
        _ ≤ ∑ _i ∈ b, (cap+1) := sum_le_sum fun i hi => hw i (hv (hb hi))
        _ = b.card * (cap+1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m cap] at sum_bound
    have sub : (v \ b).sum w + b.sum w = v.sum w := sum_sdiff hb
    apply ih (v \ b) (sdiff_ssubset hb hn) (Subset.trans sdiff_subset hv)
    · omega
    · apply Nat.ModEq.add_right_cancel hz
      rw [sub,Nat.add_zero]
      exact lv

/-- A lower certificate can be reused for the reflected upper bound.
This characterization requires no preselected order of the item labels. -/
theorem mirror {s : Finset ℕ} {w : ℕ → ℕ} {m cap x : ℕ}
    (hm : 0 < m) (hw : ∀ i ∈ s, w i ≤ cap+1) (hx : x ≤ s.sum w + cap*m) :
    Realizes s w m cap x ↔
    (∃ u ⊆ s, u.sum w ≤ x ∧ u.sum w ≡ x [MOD m]) ∧
    (∃ v ⊆ s, v.sum w ≤ s.sum w + cap*m - x ∧
       v.sum w ≡ s.sum w + cap*m - x [MOD m]) := by
  have pivot (k : ℕ) : k*m ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m k)
  constructor
  · rintro ⟨u, hu, k, hk, he⟩
    have hsub : (s \ u).sum w + u.sum w = s.sum w := sum_sdiff hu
    have hprod := Nat.mul_le_mul_right m hk
    refine ⟨⟨u,hu,by omega,?_⟩,⟨s \ u,sdiff_subset,by omega,?_⟩⟩
    · rw [← he]
      simpa using ((pivot k).add_left (u.sum w)).symm
    · have eq : s.sum w + cap*m - x = (s \ u).sum w + (cap-k)*m := by
        rw [Nat.sub_mul]
        omega
      rw [eq]
      simpa using ((pivot (cap-k)).add_left ((s \ u).sum w)).symm
  · rintro ⟨⟨u,hu,low,lu⟩,⟨v,hv,high,lv⟩⟩
    have hsub : (s \ v).sum w + v.sum w = s.sum w := sum_sdiff hv
    apply between (v := s \ v) hm hw hu low lu sdiff_subset (by omega)
    apply Nat.ModEq.add_right_cancel lv
    rw [hsub,show x + (s.sum w + cap*m - x) = s.sum w + cap*m by omega]
    simpa using ((pivot cap).add_left (s.sum w)).symm

end RoundAudit.Support
