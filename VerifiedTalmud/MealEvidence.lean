import VerifiedTalmud.Catalog

namespace Talmud.MealEvidence
open Catalog
set_option autoImplicit false

def evidence (p : Person) (e s : Prop) := p=«rav» ∧ (e ∧ s)

theorem insufficient (e s : Prop) (h : evidence «rav» e s) (l : Prop) : ((l ∧ s) ∨ (¬l ∧ e)) ↔ ((¬l ∧ s) ∨ (l ∧ e)) := by
  unfold evidence at *
  grind

theorem contrast (e s : Prop) (k : s) : ¬evidence «rav» e s ↔ ¬e := by
  unfold evidence at *
  grind

end Talmud.MealEvidence
