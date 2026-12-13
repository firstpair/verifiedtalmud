import VerifiedTalmud.Catalog

namespace Talmud.OathExistence
open Catalog
set_option autoImplicit false

def offering (p : Person) (i d m : Prop) := p=«rav» ∧ (¬m ∧ (i ∨ d))

theorem exceptional (i d m : Prop) (a : i ∨ d) : (¬ offering «rav» i d m ↔ m) ∧ (offering «rav» i d m ↔ offering «rav» d i m) := by
  unfold offering at *
  grind

theorem restriction (i d m : Prop) : (offering «rav» i d m ∧ ¬(i ∧ ¬m)) ↔ d ∧ ¬i ∧ ¬m := by
  unfold offering at *
  grind

end Talmud.OathExistence
