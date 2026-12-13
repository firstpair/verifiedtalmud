import VerifiedTalmud.Catalog

namespace Talmud.RootingWitnesses
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:1:24–25.
MODELING: The Hebrew reverses Jonah’s assignment in the next paragraph. Compare the thresholds for rooting without harmonizing the reports. The English repeats the first assignment. -/

def firstReport (p : Person) (root : Nat) (presented : Nat) := p=«rabbi-yonah» ∧ root<presented

def nextReport (p : Person) (root : Nat) (cut : Nat) := p=«rabbi-yonah» ∧ root<cut

theorem discriminatingRoots (root : Nat) (cut : Nat) (presented : Nat) : firstReport «rabbi-yonah» root presented ∧ ¬nextReport «rabbi-yonah» root cut ↔ cut≤root ∧ root<presented := by
  unfold firstReport nextReport at *
  grind

theorem earlierApproval (root : Nat) (cut : Nat) (presented : Nat) : cut≤presented → nextReport «rabbi-yonah» root cut → firstReport «rabbi-yonah» root presented := by
  unfold firstReport nextReport at *
  grind

end Talmud.RootingWitnesses
