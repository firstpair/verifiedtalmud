import VerifiedTalmud.Catalog

namespace Talmud.JobPreference
open Catalog

/- SOURCE: Bava Batra 116a:14.
MODELING: Pinhas ben Hama’s comparison based on Job. Assume a common ordered scale for hardship, without assigning numerical values to suffering. Plagues denotes the whole fifty-plague burden. -/

def reading (p : Person) (plagues : Nat) (poverty : Nat) := p=«job-of-uz» ∧ plagues<poverty

theorem lesserBurdens (plagues : Nat) (other : Nat) (poverty : Nat) : reading «job-of-uz» plagues poverty → other≤plagues → other<poverty := by
  unfold reading at *
  grind

theorem upperAlternative (plagues : Nat) (other : Nat) (poverty : Nat) : reading «job-of-uz» plagues poverty → poverty≤other → plagues<other := by
  unfold reading at *
  grind

end Talmud.JobPreference
