import VerifiedTalmud.Catalog

namespace Talmud.GroomingInstrument
open Catalog
set_option autoImplicit false

def condition (p : Person) (i l : Prop) := p=«rav» ∧ (l → i)

theorem contrast (i l : Prop) (h : condition «rav» i l) (n : ¬i) : ¬l ∧ condition «rav» True False := by
  unfold condition at *
  grind

theorem converse (i : Prop) : (condition «rav» i True ∧ condition «rav» i False) ↔ i := by
  unfold condition at *
  grind

end Talmud.GroomingInstrument
