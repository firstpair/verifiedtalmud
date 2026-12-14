import VerifiedTalmud.Catalog

namespace Talmud.GroundFastenings
open Catalog
set_option autoImplicit false

def predictions (p : Person) (f u a b : Prop) := p=«shmuel-(amora)» ∧ ((a ↔ u) ∧ (b ↔ u ∨ f))

theorem challenge (f u a b : Prop) (x : predictions «shmuel-(amora)» f u a b) : (a → b) ∧ (b ∧ ¬a ↔ f ∧ ¬u) := by
  unfold predictions at *
  grind

theorem test (u a b c : Prop) (x : predictions «shmuel-(amora)» False u a b) (y : predictions «shmuel-(amora)» True u a c) : (b ↔ c) ↔ u := by
  unfold predictions at *
  grind

end Talmud.GroundFastenings
