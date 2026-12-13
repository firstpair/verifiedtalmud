import VerifiedTalmud.Catalog

namespace Talmud.TownOath
open Catalog
set_option autoImplicit false

def oath (p : Person) (a r o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → o) ∧ (a → r))

theorem undertaking (a r o : Prop) (x : oath «rabbi-yochanan-b-napacha» a r o) (h : a) : o ∧ ¬oath «rabbi-yochanan-b-napacha» a r False := by
  unfold oath at *
  grind

theorem insufficient (a : Prop) : (oath «rabbi-yochanan-b-napacha» a False False ∧ oath «rabbi-yochanan-b-napacha» a True True) ↔ ¬a := by
  unfold oath at *
  grind

end Talmud.TownOath
