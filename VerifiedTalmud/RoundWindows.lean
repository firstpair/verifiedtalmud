import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 76a:7–8,13–17 and 76b:1–11.
MODEL: Fifths of a handbreadth. Keep the reported perimeter convention
separate from the diagonal objection. Neither is exact Euclidean geometry.
Only eligibility for one joint eruv is tested.
-/

namespace Talmud.RoundWindows
open Catalog

def caesarea (speaker : Person) (side circumference : Nat) : Prop :=
  speaker = «rabbi-yochanan-b-napacha» ∧ 2*circumference ≥ 3*(4*side)

def diagonal (side circumference : Nat) : Prop :=
  5*circumference ≥ 3*(7*side)

theorem competingBounds (s c : Nat) :
    (diagonal s c ∧ ¬ caesarea «rabbi-yochanan-b-napacha» s c) ↔
    21*s ≤ 5*c ∧ c < 6*s := by
  simp only [diagonal, caesarea, true_and]
  omega

theorem fourSquare (c : Nat) :
    (caesarea «rabbi-yochanan-b-napacha» 20 c ↔ c ≥ 120) ∧
    (diagonal 20 c ↔ c ≥ 84) := by
  simp only [diagonal, caesarea, true_and]
  omega

theorem preliminaryAnswers :
    ¬ diagonal 20 60 ∧ ¬ diagonal 20 80 ∧
    diagonal 20 84 ∧ ¬ caesarea «rabbi-yochanan-b-napacha» 20 84 := by
  unfold diagonal caesarea
  decide

/-- For the reported threshold circle, diameter eight and a centered
    four-by-four square give two handbreadths of vertical inset. -/
def roundOpening (speaker : Person) (bottom : Nat) : Prop :=
  speaker = «rabbi-yochanan-b-napacha» ∧ bottom + 10 < 50

theorem depth (b : Nat) :
    roundOpening «rabbi-yochanan-b-napacha» b ↔ 10 < 50-b := by
  simp only [roundOpening, true_and]
  omega

theorem lastTick :
    roundOpening «rabbi-yochanan-b-napacha» 39 ∧
    ¬ roundOpening «rabbi-yochanan-b-napacha» 40 ∧ (40 : Nat) < 50 := by
  unfold roundOpening
  decide

/-- Compare Rava's proposed uniform reading with Rav Nahman's distinction.
    The Boolean identifies a pair of houses as opposed to courtyards. -/
def shared (reader : Person) (houses : Bool) (w h b : Nat) : Prop :=
  20 ≤ w ∧ 20 ≤ h ∧
  ((reader = «rava» ∧ b < 50) ∨
   (reader = «rav-nachman-b-yaakov» ∧ (houses = true ∨ b < 50)))

theorem disputedOpening (houses : Bool) (w h b : Nat) :
    (shared «rav-nachman-b-yaakov» houses w h b ∧ ¬ shared «rava» houses w h b) ↔
    houses = true ∧ 20 ≤ w ∧ 20 ≤ h ∧ b ≥ 50 := by
  cases houses <;> simp [shared, «rav-nachman-b-yaakov», «rava»] <;> omega

theorem lowestEdge (w h b : Nat) (hw : 20 ≤ w) (hh : 20 ≤ h) :
    shared «rav-nachman-b-yaakov» false w h b ↔
    ∃ y, b ≤ y ∧ y < b+h ∧ y < 50 := by
  simp [shared, «rav-nachman-b-yaakov», «rava», hw, hh]
  constructor
  · intro h
    exact ⟨b,by omega⟩
  · rintro ⟨y,h⟩
    omega

inductive Ladder where | fixed | temporary | absent
  deriving DecidableEq

/-- The first answer in Rabbi Abba's exchange excludes a requirement
    of a fixed ladder, without distinguishing the two weaker readings. -/
inductive Requirement where | fixed | someLadder | none
  deriving DecidableEq

abbrev enough (r : Requirement) (l : Ladder) : Prop :=
  r = .none ∨ l = .fixed ∨ (r = .someLadder ∧ l = .temporary)

abbrev firstAnswer (questioner respondent : Person) (r : Requirement) : Prop :=
  questioner = «rabbi-abba» ∧ respondent = «rav-nachman-b-yaakov» ∧
  ∃ l, l ≠ .fixed ∧ enough r l

abbrev clarification (transmitter teacher : Person) (r : Requirement) : Prop :=
  transmitter = «rav-yosef-bar-minyumi» ∧ teacher = «rav-nachman-b-yaakov» ∧
  enough r .absent

theorem ambiguity (r : Requirement) :
    firstAnswer «rabbi-abba» «rav-nachman-b-yaakov» r ↔
    r = .someLadder ∨ r = .none := by
  cases r <;> simp [firstAnswer, enough]
  · exact ⟨.temporary, by decide⟩
  · exact ⟨.absent, by decide⟩

theorem intermediate (r : Requirement) :
    (firstAnswer «rabbi-abba» «rav-nachman-b-yaakov» r ∧
     ¬ clarification «rav-yosef-bar-minyumi» «rav-nachman-b-yaakov» r) ↔
    r = .someLadder := by
  rw [ambiguity]
  cases r <;> decide

end Talmud.RoundWindows
