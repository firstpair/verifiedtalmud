import VerifiedTalmud.Catalog

namespace Talmud.OrdinarySurety
open Catalog
set_option autoImplicit false

def direct (p : Person) (a k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (k ∨ ¬a)

theorem switch (a : Prop) : direct «rabbi-yochanan-b-napacha» a True ∧ ¬direct «rabbi-yochanan-b-napacha» a False ↔ a := by
  unfold direct at *
  grind

theorem assets (k : Prop) : (direct «rabbi-yochanan-b-napacha» True k ↔ direct «rabbi-yochanan-b-napacha» False k) ↔ k := by
  unfold direct at *
  grind

end Talmud.OrdinarySurety
