import VerifiedTalmud.Catalog

namespace Talmud.DrinkingAsEating
open Catalog
set_option autoImplicit false

def scope (p : Person) (f d e u : Prop) := p=«rebbi-abba-mari» ∧ ((e ↔ f ∨ d) ∧ (u ↔ d))

theorem gap (f d e u : Prop) (x : scope «rebbi-abba-mari» f d e u) : (e ∧ ¬u ↔ f ∧ ¬d) ∧ (u → e) := by
  unfold scope at *
  grind

theorem denial (f d e u : Prop) (x : scope «rebbi-abba-mari» f d e u) : (¬e ↔ ¬f ∧ ¬u) ∧ scope «rebbi-abba-mari» True False True False := by
  unfold scope at *
  grind

end Talmud.DrinkingAsEating
