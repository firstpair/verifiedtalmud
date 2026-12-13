import VerifiedTalmud.Catalog

namespace Talmud.TriggerLoaf
open Catalog
set_option autoImplicit false

def offering (p : Person) (a b : Prop) := p=«rava» ∧ a ∧ ¬b

theorem reverse (a b : Prop) : (¬(offering «rava» a b ↔ offering «rava» b a)) ↔ ¬(a ↔ b) := by
  unfold offering at *
  grind

theorem recover (a b : Prop) (h : ¬offering «rava» a b) (k : ¬b) : ¬a ∧ ¬offering «rava» a True := by
  unfold offering at *
  grind

end Talmud.TriggerLoaf
