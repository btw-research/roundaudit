import Progressions

namespace RoundAudit.Support

open Finset

/-- Each distinct non-pivot magnitude can appear at least m-1 times. -/
def Stock (s : Finset ℕ) (w : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ j ∈ s, m-1 ≤ (s.filter fun i => w i = w j).card

/-- The same magnitudes can be repeated without limit. The order of the
chosen labels is immaterial. A slack multiple of m may be paid by the pivot. -/
def Unlimited (s : Finset ℕ) (w : ℕ → ℕ) (m x : ℕ) : Prop :=
  ∃ (t : Finset ℕ) (f : ℕ → ℕ), (∀ i ∈ t, ∃ j ∈ s, f i = w j) ∧
       t.sum f ≤ x ∧ t.sum f ≡ x [MOD m]

theorem embed_short {s t : Finset ℕ} {w f : ℕ → ℕ} {m : ℕ}
    (hs : Stock s w m) (hc : t.card < m)
    (ha : ∀ i ∈ t, ∃ j ∈ s, f i = w j) :
    ∃ u ⊆ s, u.card = t.card ∧ u.sum w = t.sum f := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | @insert i t hi ih =>
    rw [card_insert_of_not_mem hi] at hc
    obtain ⟨u,hu,he,eq⟩ := ih (by omega) (fun k hk => ha k (mem_insert_of_mem hk))
    obtain ⟨j,hj,hf⟩ := ha i (mem_insert_self _ _)
    have ds := hs j hj
    have smaller : u.card < (s.filter fun k => w k = w j).card := by omega
    obtain ⟨k,hk,hn⟩ := exists_mem_not_mem_of_card_lt_card smaller
    have pair := mem_filter.mp hk
    refine ⟨insert k u, insert_subset pair.1 hu, ?_, ?_⟩
    · rw [card_insert_of_not_mem hn, card_insert_of_not_mem hi, he]
    · rw [sum_insert hn, sum_insert hi, pair.2, hf, eq]

/-- A least-cost walk to a prescribed residue has no need of m or more steps.
The argument below needs only nonnegative costs, so zeroes are allowed. -/
theorem restore_stock {s : Finset ℕ} {w : ℕ → ℕ} {m x : ℕ}
    (hm : 0 < m) (hs : Stock s w m) :
    Unlimited s w m x ↔ (∃ u ⊆ s, u.sum w ≤ x ∧ u.sum w ≡ x [MOD m]) := by
  constructor
  · rintro ⟨t,f,allowed,low,eq⟩
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      by_cases h : t.card < m
      · obtain ⟨u,hu,_,he⟩ := embed_short hs h allowed
        exact ⟨u,hu,he ▸ low,he ▸ eq⟩
      obtain ⟨b,hb,hn,_,hz⟩ := small_block t f m hm (by omega)
      have sub : (t \ b).sum f + b.sum f = t.sum f := sum_sdiff hb
      apply ih (t \ b) (sdiff_ssubset hb hn)
        (fun i hi => allowed i (sdiff_subset hi)) (by omega)
      apply Nat.ModEq.add_right_cancel hz
      rw [sub, Nat.add_zero]
      exact eq
  · rintro ⟨u,hu,low,eq⟩
    exact ⟨u,w,(fun i hi => ⟨i, hu hi, rfl⟩),low,eq⟩

/-- The full bounded support is obtained by intersecting one unbounded test
and the same test reflected in the capacity. -/
theorem exact_support {s : Finset ℕ} {w : ℕ → ℕ} {m cap x : ℕ}
    (hm : 0 < m) (hw : ∀ i ∈ s, w i ≤ cap+1) (hs : Stock s w m)
    (hx : x ≤ s.sum w + cap*m) :
    Realizes s w m cap x ↔
    Unlimited s w m x ∧ Unlimited s w m (s.sum w + cap*m - x) := by
  rw [mirror hm hw hx, restore_stock hm hs, restore_stock hm hs]

/-- At the next smaller pivot capacity A-2 there is a missing value between
two realizable values in residue zero, for every coprime pair m and A. -/
theorem sharp {m A : ℕ} (hm : 0 < m) (hA : 2 ≤ A) (h : Nat.Coprime m A) :
    Realizes (range m) (fun _ => A) m (A-2) 0 ∧
    ¬ Realizes (range m) (fun _ => A) m (A-2) ((A-1)*m) ∧
    Realizes (range m) (fun _ => A) m (A-2) (A*m) := by
  refine ⟨⟨∅,empty_subset _,0,by omega,by simp⟩,?_,
    ⟨range m,Subset.rfl,0,by omega,by simp [Nat.mul_comm]⟩⟩
  rintro ⟨u,hu,k,hk,he⟩
  have sum : u.sum (fun _ => A) = u.card*A := by simp
  rw [sum] at he
  have dv : m ∣ u.card*A + k*m := he.symm ▸ (dvd_mul_left m (A-1))
  have dc := h.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left m k)).mp dv)
  by_cases hu0 : u.card = 0
  · rw [hu0,zero_mul,zero_add] at he
    have := Nat.eq_of_mul_eq_mul_right hm he
    omega
  · have heq := Nat.mul_le_mul_right A (Nat.le_of_dvd (by omega) dc)
    have hl := Nat.mul_lt_mul_of_pos_right (show A-1 < A by omega) hm
    rw [Nat.mul_comm m A] at heq
    omega

end RoundAudit.Support
