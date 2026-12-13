import VerifiedTalmud.Catalog

namespace Talmud.ClashingClaims
open Catalog
set_option autoImplicit false

def reading (p : Person) (f m : Prop) := p=«rav-pappa» ∧ f ∧ m

theorem need (f m : Prop) : ¬reading «rav-pappa» f m ↔ ¬f ∨ ¬m := by
  unfold reading at *
  grind

theorem independent (f m : Prop) (x : reading «rav-pappa» f m) : f ∧ ¬reading «rav-pappa» f False ∧ ¬reading «rav-pappa» False m := by
  unfold reading at *
  grind

end Talmud.ClashingClaims
