import VerifiedTalmud.Catalog

namespace Talmud.WovenCloak
open Catalog
set_option autoImplicit false

def make (p : Person) (f c : Prop) := p=«rav-pappa» ∧ ((f ∧ ¬c) ∨ (¬f ∧ c))

theorem textileException (c : Prop) : (¬ make «rav-pappa» False c ∧ make «rav-pappa» True False) ↔ ¬c := by
  unfold make at *
  grind

theorem textilePolicy (v : Prop) : ¬((make «rav-pappa» False False ↔ v) ∧ (make «rav-pappa» False True ↔ v)) ∧ (make «rav-pappa» False True ↔ make «rav-pappa» True False) := by
  unfold make at *
  grind

end Talmud.WovenCloak
