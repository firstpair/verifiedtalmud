import VerifiedTalmud.Catalog

namespace Talmud.AncestralSurname
open Catalog
set_option autoImplicit false

def surname (p : Person) (g : Nat) := p=«rabbi-shimon-b-elazar» ∧ (g≤3)

theorem dispute (g : Nat) : (g≤10 ∧ ¬surname «rabbi-shimon-b-elazar» g) ↔ 4≤g ∧ g≤10 := by
  unfold surname at *
  grind

theorem age (g k : Nat) (h : surname «rabbi-shimon-b-elazar» g) : (¬surname «rabbi-shimon-b-elazar» (g+k) ∧ g+k≤10) ↔ 3-g<k ∧ k≤10-g := by
  unfold surname at *
  grind

end Talmud.AncestralSurname
