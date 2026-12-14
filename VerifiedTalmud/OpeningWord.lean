import VerifiedTalmud.Catalog

namespace Talmud.OpeningWord
open Catalog
set_option autoImplicit false

def bound (p : Person) (o f : Prop) := p=«rabbi-yudan» ∧ (¬o ∨ f)

theorem order (o : Prop) : (bound «rabbi-yudan» o True ∧ ¬bound «rabbi-yudan» o False) ↔ o := by
  unfold bound at *
  grind

theorem typeChange (f : Prop) : (bound «rabbi-yudan» False f ∧ ¬bound «rabbi-yudan» True f) ↔ ¬f := by
  unfold bound at *
  grind

end Talmud.OpeningWord
