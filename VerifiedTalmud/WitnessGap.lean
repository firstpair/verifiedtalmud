import VerifiedTalmud.Catalog

namespace Talmud.WitnessGap
open Catalog
set_option autoImplicit false

def blank (p : Person) (g f : Nat) := p=«hizkiyah-b-hiyya» ∧ f≤g ∧ g-f<4

theorem needed (g f : Nat) (h : f≤g) : blank «hizkiyah-b-hiyya» g f ↔ g≤f+3 := by
  unfold blank at *
  grind

theorem edge (f : Nat) : blank «hizkiyah-b-hiyya» 4 f ↔ 1≤f ∧ f≤4 := by
  unfold blank at *
  grind

end Talmud.WitnessGap
