import VerifiedTalmud.Catalog

namespace Talmud.DetailScope
open Catalog
set_option autoImplicit false

def readings (g d i : Prop) := ((i → g) ∧ (d → i))

theorem agreement (g d : Prop) (h : d → g) : (∀ i : Prop, readings g d i → (i ↔ d)) ↔ (g → d) := by
  unfold readings at *
  constructor
  · intro a
    exact (a g ⟨id, h⟩).mp
  · grind

theorem disputed (g d : Prop) : (readings g d True ∧ readings g d False) ↔ g ∧ ¬d := by
  unfold readings at *
  grind

end Talmud.DetailScope
