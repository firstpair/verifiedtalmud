import VerifiedTalmud.Catalog

namespace Talmud.DyedCloth
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 3:1:1.
MODELING: Model one affected cloth and the sages’ two hundred unaffected pieces, with Meir’s treatment applying throughout a genuine mixture. -/

def allAffected (p : Person) (clean : Nat) (total : Nat) := p=«rabbi-meir» ∧ 0<clean ∧ total=clean+1

def lift (clean : Nat) := 200≤clean

theorem disputedSize (clean : Nat) (total : Nat) : allAffected «rabbi-meir» clean total → (lift clean ↔ 201≤total) := by
  unfold allAffected lift at *
  grind

theorem singleAddition (clean : Nat) (total : Nat) : allAffected «rabbi-meir» clean total → (¬lift clean ∧ lift (clean+1) ↔ total=200) := by
  unfold allAffected lift at *
  grind

end Talmud.DyedCloth
