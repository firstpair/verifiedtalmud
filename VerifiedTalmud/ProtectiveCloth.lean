import VerifiedTalmud.Catalog

namespace Talmud.ProtectiveCloth
open Catalog
set_option autoImplicit false

def purpose (p : Person) (g w r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (g ∧ ¬w ∧ ¬r)

theorem weather (g w r : Prop) : (purpose «rabbi-yochanan-b-napacha» g False False ∧ ¬ purpose «rabbi-yochanan-b-napacha» g w r) ↔ g ∧ (w ∨ r) := by
  unfold purpose at *
  grind

theorem remove (g r : Prop) : (purpose «rabbi-yochanan-b-napacha» g False r ∧ ¬ purpose «rabbi-yochanan-b-napacha» g True r) ↔ g ∧ ¬r := by
  unfold purpose at *
  grind

end Talmud.ProtectiveCloth
