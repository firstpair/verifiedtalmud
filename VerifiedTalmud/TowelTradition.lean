import VerifiedTalmud.Catalog

namespace Talmud.TowelTradition
open Catalog
set_option autoImplicit false

def authority (p : Person) (a r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a → ¬r))

theorem attribution (a r : Prop) (x : authority «rabbi-yochanan-b-napacha» a r) (h : r) : ¬a ∧ ¬authority «rabbi-yochanan-b-napacha» True True := by
  unfold authority at *
  grind

theorem scope (a : Prop) : (authority «rabbi-yochanan-b-napacha» a True ∧ authority «rabbi-yochanan-b-napacha» a False) ↔ ¬a := by
  unfold authority at *
  grind

end Talmud.TowelTradition
