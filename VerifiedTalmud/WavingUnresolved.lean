import VerifiedTalmud.Catalog

namespace Talmud.WavingUnresolved
open Catalog
set_option autoImplicit false

def bond (p : Person) (s w e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∨ w ∧ e)

theorem common (w : Prop) : bond «rabbi-yochanan-b-napacha» True w True ∧ bond «rabbi-yochanan-b-napacha» True w False := by
  unfold bond at *
  grind

theorem diagnostic (s w : Prop) : bond «rabbi-yochanan-b-napacha» s w True ∧ ¬bond «rabbi-yochanan-b-napacha» s w False ↔ w ∧ ¬s := by
  unfold bond at *
  grind

end Talmud.WavingUnresolved
