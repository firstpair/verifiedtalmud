import VerifiedTalmud.Catalog

namespace Talmud.EssentialConfession
open Catalog
set_option autoImplicit false

def sufficiency (p : Person) (s a d : Prop) := p=«mar-zutra» ∧ ((s → a) ∧ (a → ¬d))

theorem evidence (s a d : Prop) (h : sufficiency «mar-zutra» s a d) (x : s) : a ∧ ¬d := by
  unfold sufficiency at *
  grind

theorem limit : sufficiency «mar-zutra» False True False ∧ sufficiency «mar-zutra» False False True := by
  unfold sufficiency at *
  grind

end Talmud.EssentialConfession
