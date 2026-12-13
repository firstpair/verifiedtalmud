import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 99a:2–5 and Yoma 21a:8.
MODELING: transverse lengths in whole cubits. A projection accounts
only for occupied width. No claim of a physical reconstruction follows.
The question is whether a contradiction follows from the measurements.
-/
namespace Talmud.Cherubs
open Catalog

def transmitted (reporter teacher : Person) (wall wing : Nat) :=
  reporter = ravnai ∧ teacher = «shmuel-(amora)» ∧ wall = 20 ∧ wing = 5

/-- Both bodies would have to contribute zero *additional* width
under the additive reading, even if they have unequal widths. -/
theorem straight_line (wall wing a b : Nat)
    (h : transmitted ravnai «shmuel-(amora)» wall wing) :
    4 * wing + a + b ≤ wall ↔ a = 0 ∧ b = 0 := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  omega

def arkSpace (p : Person) (clearance : Nat) :=
  p = «rabbi-levi» ∧ clearance = 10

theorem shared_obstruction (wall wing clearance : Nat)
    (h : transmitted ravnai «shmuel-(amora)» wall wing)
    (k : arkSpace «rabbi-levi» clearance) (extra : Nat) :
    (2 * clearance + extra ≤ wall ↔ 4 * wing + extra ≤ wall) ∧
    (2 * clearance + extra ≤ wall ↔ extra = 0) := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  omega

/- DISPUTE: Abaye puts the bodies under the wings. Rava offsets the
figures in depth. Rav Ashi interleaves wings. Rav Pappa bends them,
and Rav Huna son of Rav Yehoshua allows a wider upper storey.
Only the two inward five-cubit wings interleave in this model.
The budget s has the same units but a different meaning in each line. -/
def possible (p : Person) (a b s : Nat) : Prop :=
  if p = abaye then max 10 a + max 10 b ≤ 20
  else if p = rava then s ≤ min (10 + a) (10 + b) ∧ 10 + a + (10 + b) - s ≤ 20
  else if p = «rav-ashi» then s ≤ 5 ∧ 20 - s + a + b ≤ 20
  else if p = «rav-pappa» then s ≤ 5 ∧ 4 * (5 - s) + a + b ≤ 20
  else if p = «rav-huna-b-r-yehoshua» then 20 + a + b ≤ 20 + s
  else if p = «rav-aha-b-yaakov» then (20 + a + b) * (20 + a + b) ≤ 20 * 20 + 20 * 20
  else False

theorem under_wings (a b : Nat) :
    possible abaye a b 0 ↔ a ≤ 10 ∧ b ≤ 10 := by
  change max 10 a + max 10 b ≤ 20 ↔ _
  omega

theorem staggered (a b : Nat) :
    (∃ s, possible rava a b s) ↔ possible abaye a b 0 := by
  rw [under_wings]
  change (∃ s, s ≤ min (10 + a) (10 + b) ∧ 10 + a + (10 + b) - s ≤ 20) ↔ _
  constructor
  · rintro ⟨s,h,k⟩
    omega
  · intro h
    exact ⟨a+b, by omega⟩

theorem overlap (a b s : Nat) :
    possible «rav-ashi» a b s ↔ a + b ≤ s ∧ s ≤ 5 := by
  change (s ≤ 5 ∧ 20 - s + a + b ≤ 20) ↔ _
  omega

theorem folding (a b s : Nat) :
    possible «rav-pappa» a b s ↔ a + b ≤ 4 * s ∧ s ≤ 5 := by
  change (s ≤ 5 ∧ 4 * (5 - s) + a + b ≤ 20) ↔ _
  omega

theorem widening (a b s : Nat) :
    possible «rav-huna-b-r-yehoshua» a b s ↔ a + b ≤ s := by
  change 20 + a + b ≤ 20 + s ↔ _
  omega

theorem equal_savings (a b s : Nat) (hs : s ≤ 5) :
    possible «rav-pappa» a b s ↔ possible «rav-huna-b-r-yehoshua» a b (4 * s) := by
  rw [folding, widening]
  exact and_iff_left hs

theorem diagonal (a b : Nat) :
    possible «rav-aha-b-yaakov» a b 0 ↔ a + b ≤ 8 := by
  change (20 + a + b) * (20 + a + b) ≤ 800 ↔ _
  constructor
  · intro h
    by_cases e : 29 ≤ 20 + a + b
    · have bad := Nat.le_trans (Nat.mul_self_le_mul_self e) h
      contradiction
    · omega
  · intro h
    exact Nat.le_trans (Nat.mul_self_le_mul_self (show 20 + a + b ≤ 28 by omega)) (by decide)

theorem diagonal_without_interleaving (a b : Nat) :
    (possible «rav-aha-b-yaakov» a b 0 ∧ ¬ ∃ s, possible «rav-ashi» a b s) ↔
      6 ≤ a+b ∧ a+b ≤ 8 := by
  simp only [overlap, diagonal]
  constructor
  · rintro ⟨k,n⟩
    have h : ¬ (a+b ≤ 5 ∧ 5 ≤ 5) := fun z => n ⟨5,z⟩
    omega
  · intro h
    refine ⟨h.2, ?_⟩
    rintro ⟨s,k⟩
    omega

/-- A family of positive widths suffices under each alternative. -/
theorem six_alternatives (a b : Nat) (ha : 0 < a) (hb : 0 < b) (small : a+b ≤ 5) :
    ¬ (4 * 5 + a + b ≤ 20) ∧ possible abaye a b 0 ∧
    (∃ s, possible rava a b s) ∧ possible «rav-aha-b-yaakov» a b 0 ∧
    possible «rav-huna-b-r-yehoshua» a b (a+b) ∧
    possible «rav-pappa» a b 2 ∧ possible «rav-ashi» a b (a+b) := by
  rw [staggered, under_wings, diagonal, widening, folding, overlap]
  omega

end Talmud.Cherubs
