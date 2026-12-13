import VerifiedTalmud.Catalog

namespace Talmud.SistersHearing
open Catalog
set_option autoImplicit false

def outcomes (h g d : Prop) := ((h → ¬g ∧ d) ∧ (¬h → g ∧ ¬d))

theorem reciprocal (h g d : Prop) (x : outcomes h g d) : (g ↔ ¬d) ∧ (h ↔ d) := by
  unfold outcomes at *
  grind

theorem reverse (h g d : Prop) (x : outcomes h g d) : outcomes (¬h) d g ∧ ¬outcomes (¬h) g d := by
  unfold outcomes at *
  by_cases b : h <;> grind

end Talmud.SistersHearing
