import VerifiedTalmud.Catalog

namespace Talmud.AnimalTitheBridge
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:2:5.
MODELING: Model Jonah's proposed analogy by testing a joined threshold of ten against separate groups, without treating exempt middle animals as counted or deciding the analogy. -/

def joined (p : Person) (west : Nat) (east : Nat) := p=«rabbi-yonah» ∧ 10≤west+east

def separate (west : Nat) (east : Nat) := 10≤west ∨ 10≤east

theorem usefulTest (west : Nat) (east : Nat) : joined «rabbi-yonah» west east ∧ ¬separate west east ↔ west<10 ∧ east<10 ∧ 10≤west+east := by
  unfold joined separate at *
  grind

theorem exampleIsTight (west : Nat) (east : Nat) (exemptMiddle : Nat) : west=5 → east=5 → exemptMiddle=5 → joined «rabbi-yonah» west east ∧ ¬separate west east ∧ ¬joined «rabbi-yonah» (west-1) east ∧ west+east+exemptMiddle=15 := by
  unfold joined separate at *
  grind

end Talmud.AnimalTitheBridge
