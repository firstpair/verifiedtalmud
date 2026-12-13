import VerifiedTalmud.Catalog

namespace Talmud.ExposedRoots
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:8:3.
MODELING: The transmitted root distinction uses three handbreadths. Test height alone given the translation’s variant on the action. -/

def exposedRoots (p : Person) (height : Nat) := p=rav ∧ (3≤height)

theorem criterion (height : Nat) (_h : exposedRoots rav height) (n : Nat) : ¬exposedRoots rav (height-n) ↔ height<n+3 := by
  unfold exposedRoots at *
  grind

theorem consequence (height : Nat) : ¬exposedRoots rav height ∧ exposedRoots rav (height+1) ↔ height=2 := by
  unfold exposedRoots at *
  grind

end Talmud.ExposedRoots
