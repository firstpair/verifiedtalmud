import VerifiedTalmud.Catalog

namespace Talmud.MealExclusions
open Catalog
set_option autoImplicit false

def screen (d f : Prop) := (¬d ∧ ¬f)

theorem oneSided (d f : Prop) (h : ¬(d ∧ f)) : (¬d ∧ ¬screen d f ↔ f) ∧ (¬f ∧ ¬screen d f ↔ d) := by
  unfold screen at *
  grind

theorem interval (d f u v : Prop) (a : screen d f) (h : u ∨ v) (k : ¬(u ∧ v)) : ¬screen u v ∧ ¬((d ↔ u) ∧ (f ↔ v)) ∧ ((d ↔ u) ∨ (f ↔ v)) := by
  unfold screen at *
  grind

end Talmud.MealExclusions
