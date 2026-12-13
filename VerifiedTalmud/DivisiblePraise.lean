import VerifiedTalmud.Catalog

namespace Talmud.DivisiblePraise
open Catalog
set_option autoImplicit false

def spellings (w s e : Prop) := ((s ↔ w) ∧ (e ↔ ¬w))

theorem trade (w s e : Prop) (x : spellings w s e) : (e ↔ ¬s) ∧ (w ↔ ¬e) := by
  unfold spellings at *
  grind

theorem reconstruct (s e : Prop) : (spellings True s e ∨ spellings False s e) ↔ (s ↔ ¬e) := by
  unfold spellings at *
  grind

end Talmud.DivisiblePraise
