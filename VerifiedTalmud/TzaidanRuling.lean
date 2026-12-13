import VerifiedTalmud.Catalog

namespace Talmud.TzaidanRuling
open Catalog
set_option autoImplicit false

def usage (p : Person) (q h u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((u → ¬q ∧ ¬h))

theorem precedent (p u : Prop) (x : usage «rabbi-yochanan-b-napacha» p True u) : ¬u ∧ usage «rabbi-yochanan-b-napacha» (¬p) True u := by
  unfold usage at *
  grind

theorem independence (p h : Prop) : (usage «rabbi-yochanan-b-napacha» p h True ∧ usage «rabbi-yochanan-b-napacha» p h False) ↔ ¬p ∧ ¬h := by
  unfold usage at *
  grind

end Talmud.TzaidanRuling
