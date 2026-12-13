import VerifiedTalmud.Catalog

namespace Talmud.StrawDoor
open Catalog

/- SOURCE: Eruvin 11b:9.
MODELING: Hisda’s necessary strength test in common load units, with a heavier proposed test. No requirement to install an actual door. -/

def passes (p : Person) (capacity : Nat) (straw : Nat) := p=«rav-chisda» ∧ straw≤capacity

theorem alternativeLoad (capacity : Nat) (straw : Nat) (heavy : Nat) : passes «rav-chisda» capacity straw ∧ ¬passes «rav-chisda» capacity heavy ↔ straw≤capacity ∧ capacity<heavy := by
  unfold passes at *
  grind

theorem minimumReinforcement (capacity : Nat) (straw : Nat) (added : Nat) : passes «rav-chisda» (capacity+added) straw ↔ straw-capacity≤added := by
  unfold passes at *
  grind

end Talmud.StrawDoor
