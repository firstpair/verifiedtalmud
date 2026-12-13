import VerifiedTalmud.Catalog

namespace Talmud.BetrothalOath
open Catalog
set_option autoImplicit false

def later (p : Person) (w m : Prop) := p=«rav-pappa» ∧ (w ∧ m)

theorem timing (w m : Prop) : (later «rav-pappa» w m ∧ ¬ later «rav-pappa» w False) ↔ w ∧ m := by
  unfold later at *
  grind

theorem alternative (w m g : Prop) : ((later «rav-pappa» w m ∨ g) ∧ ¬ later «rav-pappa» w m) ↔ g ∧ (¬w ∨ ¬m) := by
  unfold later at *
  grind

end Talmud.BetrothalOath
