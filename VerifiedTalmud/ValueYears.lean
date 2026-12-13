import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 18a:13–15 and 18b:3,5–13.
MODEL: Day zero marks completion of the indicated year. Compare the
following days, leaving the extra month as a positive parameter. For
whole-year reckoning compare a personal anniversary with a calendar turn.
-/

namespace Talmud.ValueYears
open Catalog

def laterBand (teacher : Person) (month day : Nat) : Prop :=
  teacher = «rabbi-eliezer-b-hyrcanus» ∧ month + 1 ≤ day

theorem disputedDays (m d : Nat) :
    (1 ≤ d ∧ ¬ laterBand «rabbi-eliezer-b-hyrcanus» m d) ↔ 0 < d ∧ d ≤ m := by
  simp [laterBand]
  omega

theorem firstChange (m d : Nat) :
    (¬ laterBand «rabbi-eliezer-b-hyrcanus» m d ∧
      laterBand «rabbi-eliezer-b-hyrcanus» m (d+1)) ↔ d = m := by
  simp [laterBand]
  omega

theorem analogyHasEffect (m : Nat) :
    (∃ day, 0 < day ∧ ¬ laterBand «rabbi-eliezer-b-hyrcanus» m day) ↔ 0 < m := by
  constructor
  · rintro ⟨d,h⟩
    have := (disputedDays m d).mp h
    omega
  · intro h
    exact ⟨1, (disputedDays m 1).mpr ⟨by decide,h⟩⟩

/-- Vary amounts symbolically to model both directions of the tariff. -/
def amount (teacher : Person) (m d old next : Nat) : Nat :=
  if teacher = «rabbi-eliezer-b-hyrcanus» ∧ m + 1 ≤ d then next else old

def ordinary (d a b : Nat) : Nat := if d = 0 then a else b

theorem direction (m d a b : Nat) (hd : 0 < d) :
    (amount «rabbi-eliezer-b-hyrcanus» m d a b < ordinary d a b ↔ d ≤ m ∧ a < b) ∧
    (ordinary d a b < amount «rabbi-eliezer-b-hyrcanus» m d a b ↔ d ≤ m ∧ b < a) := by
  unfold amount ordinary
  simp only [true_and]
  split <;> split <;> omega

/-- Events are integer timestamps on a fixed grid. The anniversary
    and the intervening public year boundary are supplied as data. -/
def stillFirst (speaker : Person) (start anniversary now : Nat) : Prop :=
  speaker = «rav-aha-b-yaakov» ∧ start ≤ now ∧ now < anniversary

theorem afterNewYear (s turn anniversary t : Nat) (hs : s ≤ turn) :
    (stillFirst «rav-aha-b-yaakov» s anniversary t ∧ turn ≤ t) ↔
    turn ≤ t ∧ t < anniversary := by
  simp [stillFirst]
  omega

theorem personalMatters (s turn a : Nat) (hs : s ≤ turn) :
    (∃ t, stillFirst «rav-aha-b-yaakov» s a t ∧ turn ≤ t) ↔ turn < a := by
  constructor
  · rintro ⟨t,⟨_,_,ht⟩,hy⟩
    omega
  · intro h
    exact ⟨turn, ⟨rfl,hs,h⟩,Nat.le_refl _⟩

/-- Applications distinguished at 18b:12–13. -/
abbrev applies (authority : Person) (valuation : Bool) : Prop :=
  authority = «rav» ∨ (authority = «rav-yosef-b-chiyya» ∧ valuation = false)

theorem overlap :
    ¬ (∀ topic, applies «rav» topic → ¬ applies «rav-yosef-b-chiyya» topic) ∧
    applies «rav» true := by
  decide

end Talmud.ValueYears
