import VerifiedTalmud.Catalog

namespace Talmud.AlmondVersions
open Catalog

/- SOURCE: Chullin 25b:6–8.
MODELING: Count only bitter almonds. Compare the size distinction with the two reports from Ishmael son of Yose about his father’s view. Do not conflate the rival reports. -/

def graded (small : Nat) (due : Nat) := due=small

def exemption (p : Person) (due : Nat) := p=«rabbi-yishmael-b-yose» ∧ due=0

def inclusive (p : Person) (small : Nat) (large : Nat) (due : Nat) := p=«rabbi-yishmael-b-yose» ∧ due=small+large

theorem agreementSets (small : Nat) (large : Nat) (due : Nat) : graded small due → (exemption «rabbi-yishmael-b-yose» due ↔ small=0) ∧ (inclusive «rabbi-yishmael-b-yose» small large due ↔ large=0) := by
  unfold graded exemption inclusive at *
  grind

theorem relativeDeviation (small : Nat) (large : Nat) (due : Nat) : graded small due → (due<small+large-due ↔ small<large) := by
  unfold graded at *
  grind

end Talmud.AlmondVersions
