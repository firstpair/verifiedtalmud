import VerifiedTalmud.Catalog

namespace Talmud.LearningCompany
open Catalog
set_option autoImplicit false

def readings (p : Person) (g f u i : Prop) := p=«rav-ashi» ∧ ((g → f) ∧ (u → i))

theorem overlap (g f u i : Prop) (x : readings «rav-ashi» g f u i) (h : ¬(f ∧ i)) : ¬(g ∧ u) := by
  unfold readings at *
  grind

theorem noConverse (g f : Prop) (x : g → f) : ¬readings «rav-ashi» g f True False ∧ readings «rav-ashi» g f True True := by
  unfold readings at *
  grind

end Talmud.LearningCompany
