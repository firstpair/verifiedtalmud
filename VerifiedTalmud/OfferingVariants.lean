import VerifiedTalmud.Catalog

namespace Talmud.OfferingVariants
open Catalog
set_option autoImplicit false

def valid (p : Person) (a : Prop) := p=«shimon-bar-yochai» ∨ (p=«rava» ∧ ¬a)

theorem contrast (a : Prop) : (valid «shimon-bar-yochai» a ∧ ¬valid «rava» a) ↔ a := by
  have distinct : «shimon-bar-yochai» ≠ «rava» := by decide
  unfold valid at *
  grind

theorem limits (a : Prop) : (valid «shimon-bar-yochai» a ↔ valid «rava» a) ↔ ¬a := by
  have distinct : «shimon-bar-yochai» ≠ «rava» := by decide
  unfold valid at *
  grind

end Talmud.OfferingVariants
