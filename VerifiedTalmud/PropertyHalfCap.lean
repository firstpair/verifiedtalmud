import VerifiedTalmud.Catalog

namespace Talmud.PropertyHalfCap
open Catalog
set_option autoImplicit false

def ceiling (p : Person) (v a h : Nat) := p=«abaye» ∧ (a+a≤v ∧ h+h≤v)

theorem joint (v a h : Nat) (x : ceiling «abaye» v a h) : a+h≤v ∧ (a+h=v → a=h) := by
  unfold ceiling at *
  grind

theorem downturn (v a h : Nat) (x : ceiling «abaye» v a h) (y : v<a+a+2) : h≤a ∧ ¬(ceiling «abaye» v (a+1) h) := by
  unfold ceiling at *
  grind

end Talmud.PropertyHalfCap
