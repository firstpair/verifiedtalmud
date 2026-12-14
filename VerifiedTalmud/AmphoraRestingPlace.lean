import VerifiedTalmud.Catalog

namespace Talmud.AmphoraRestingPlace
open Catalog
set_option autoImplicit false

def liable (d h u l : Prop) := (l ↔ u ∧ (h ∨ d))

theorem placement (h u a b : Prop) (x : liable False h u a) (y : liable True h u b) : (¬(a ↔ b) ↔ u ∧ ¬h) ∧ (a → b) := by
  unfold liable at *
  grind

theorem timing (d u a b : Prop) (x : liable d False u a) (y : liable d True u b) : (b ∧ ¬a ↔ u ∧ ¬d) := by
  unfold liable at *
  grind

end Talmud.AmphoraRestingPlace
