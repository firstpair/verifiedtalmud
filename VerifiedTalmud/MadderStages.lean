import VerifiedTalmud.Catalog

namespace Talmud.MadderStages
open Catalog
set_option autoImplicit false

def reports (p : Person) (n g : Nat) := p=«abaye» ∧ (n=3 ∧ g=0 ∨ n=5 ∧ g=1 ∨ n=7 ∧ g=2)

theorem spacing (n g m h : Nat) (x : reports «abaye» n g) (y : reports «abaye» m h) : n+2*h=m+2*g := by
  unfold reports at *
  grind

theorem intermediate (n g m h : Nat) (x : reports «abaye» n g) (y : reports «abaye» m h) (z : n+2<m) : reports «abaye» ((n+m)/2) 1 ∧ h=g+2 := by
  unfold reports at *
  grind

end Talmud.MadderStages
