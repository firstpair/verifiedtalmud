import VerifiedTalmud.Catalog

namespace Talmud.SchoolRemainders
open Catalog

/- SOURCE: Ketubot 106a:7.
MODELING: Compare the four hundred remaining in the school of Rabbah and Rav Yosef with the two hundred of the second report. Do not choose among the three later school attributions. Initial attendance is unknown. -/

def remnant (p : Person) (first : Nat) := p=«rabbah-b-nachmani» ∧ first=400

def other (later : Nat) := later=200

theorem equalAttendance (first : Nat) (later : Nat) (departedFirst : Nat) (departedLater : Nat) : remnant «rabbah-b-nachmani» first → other later → (first+departedFirst=later+departedLater ↔ departedLater=departedFirst+200) := by
  unfold remnant other at *
  grind

theorem reversalPoint (first : Nat) (later : Nat) (departedFirst : Nat) (departedLater : Nat) : remnant «rabbah-b-nachmani» first → other later → (first+departedFirst<later+departedLater ↔ departedFirst+200<departedLater) := by
  unfold remnant other at *
  grind

end Talmud.SchoolRemainders
