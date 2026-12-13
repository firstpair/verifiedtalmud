import VerifiedTalmud.Catalog

namespace Talmud.MournerConsistency
open Catalog
set_option autoImplicit false

def consistent (m d f : Prop) := ((m → ¬f) ∧ (¬m → ¬d))

theorem dilemma (m d f : Prop) (x : d) (y : f) : ¬consistent m d f := by
  unfold consistent at *
  grind

theorem possible (d f : Prop) : (∃ m : Prop, consistent m d f) ↔ ¬(d ∧ f) := by
  unfold consistent
  constructor
  · rintro ⟨m, h⟩
    grind
  · intro h
    exact ⟨d, by grind⟩

end Talmud.MournerConsistency
