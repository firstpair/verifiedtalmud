import VerifiedTalmud.Catalog

namespace Talmud.ConsecratedObject
open Catalog
set_option autoImplicit false

def landTest (p : Person) (o l d f : Prop) := p=«rabbi-yudan» ∧ ((o → ¬l) ∧ (f → l) ∧ (d → ¬f))

theorem objection (o l d f : Prop) (x : landTest «rabbi-yudan» o l d f) (h : o) : ¬l ∧ ¬f ∧ landTest «rabbi-yudan» o l True f := by
  unfold landTest at *
  grind

theorem remaining (o l d f : Prop) (x : landTest «rabbi-yudan» o l d f) : (landTest «rabbi-yudan» o l d True ↔ ¬o ∧ l ∧ ¬d) := by
  unfold landTest at *
  grind

end Talmud.ConsecratedObject
