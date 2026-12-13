import VerifiedTalmud.Catalog

namespace Talmud.DuplicateTowns
open Catalog
set_option autoImplicit false

def concern (p : Person) (c d : Prop) := p=«rabbah-b-nachmani» ∧ c ∧ d

theorem court (c d : Prop) (h : c) : ¬concern «rabbah-b-nachmani» c d ↔ ¬d := by
  unfold concern at *
  grind

theorem change (c d : Prop) : concern «rabbah-b-nachmani» c True ∧ ¬concern «rabbah-b-nachmani» c d ↔ c ∧ ¬d := by
  unfold concern at *
  grind

end Talmud.DuplicateTowns
