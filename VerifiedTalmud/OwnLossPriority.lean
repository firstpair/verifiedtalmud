import VerifiedTalmud.Catalog

namespace Talmud.OwnLossPriority
open Catalog

/- SOURCE: Bava Metzia 30a:17.
MODELING: Test the proposed ground addressed by Yehuda's report of Rav. Count monetary values in common units and isolate only the strict excess of the finder's lost labor. -/

def priority (p : Person) (labor : Nat) (object : Nat) := p=rav ∧ object<labor

theorem raisingRecoveredValue (labor : Nat) (object : Nat) (increase : Nat) : priority rav labor object → (¬priority rav labor (object+increase) ↔ labor-object≤increase) := by
  unfold priority at *
  grind

theorem effectOfEqualCosts (labor : Nat) (object : Nat) (increase : Nat) : priority rav (labor+increase) (object+increase) ↔ priority rav labor object := by
  unfold priority at *
  grind

end Talmud.OwnLossPriority
