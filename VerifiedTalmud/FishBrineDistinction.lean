import VerifiedTalmud.Catalog

namespace Talmud.FishBrineDistinction
open Catalog
set_option autoImplicit false

def categories (p : Person) (s l f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((l ↔ s) ∧ (l → f))

theorem fluid (s l f : Prop) (x : categories «rabbi-yochanan-b-napacha» s l f) (y : ¬f) : ¬s ∧ ¬l := by
  unfold categories at *
  grind

theorem body : categories «rabbi-yochanan-b-napacha» False False False ∧ categories «rabbi-yochanan-b-napacha» False False True := by
  unfold categories at *
  grind

end Talmud.FishBrineDistinction
