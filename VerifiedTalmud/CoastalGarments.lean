import VerifiedTalmud.Catalog

namespace Talmud.CoastalGarments
open Catalog
set_option autoImplicit false

def exempt (p : Person) (c o u : Prop) := p=«rabbi-yose-b-chalafta» ∧ (c ∧ o ∧ ¬u)

theorem alternatives (c o u : Prop) : ((c ∨ o) ∧ ¬u ∧ ¬exempt «rabbi-yose-b-chalafta» c o u) ↔ (¬u ∧ ¬(c ↔ o)) := by
  unfold exempt at *
  grind

theorem transition (c o : Prop) : ¬(exempt «rabbi-yose-b-chalafta» c o False ↔ exempt «rabbi-yose-b-chalafta» c o True) ↔ c ∧ o := by
  unfold exempt at *
  grind

end Talmud.CoastalGarments
