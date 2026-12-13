import VerifiedTalmud.Catalog

namespace Talmud.PoleCategories
open Catalog
set_option autoImplicit false

def categories (p : Person) (v f c r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((f → c) ∧ (v → r))

theorem independent (c r : Prop) (x : categories «rabbi-yochanan-b-napacha» True True c r) : c ∧ r ∧ ¬(c ↔ ¬r) := by
  unfold categories at *
  grind

theorem missing (v f : Prop) (x : categories «rabbi-yochanan-b-napacha» v f False True) : ¬f ∧ (categories «rabbi-yochanan-b-napacha» v f True False ↔ ¬v) := by
  unfold categories at *
  grind

end Talmud.PoleCategories
