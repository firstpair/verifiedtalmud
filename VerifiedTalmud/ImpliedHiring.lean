import VerifiedTalmud.Catalog

namespace Talmud.ImpliedHiring
open Catalog
set_option autoImplicit false

def barred (p : Person) (w s : Prop) := p=«rabbi-yehoshua-b-korha» ∧ (w ∧ s)

theorem contrast (w : Prop) : (¬barred «rabbi-yehoshua-b-korha» w False ∧ barred «rabbi-yehoshua-b-korha» w True) ↔ w := by
  unfold barred at *
  grind

theorem test (w s : Prop) : (w ∧ ¬barred «rabbi-yehoshua-b-korha» w s) ↔ w ∧ ¬s := by
  unfold barred at *
  grind

end Talmud.ImpliedHiring
