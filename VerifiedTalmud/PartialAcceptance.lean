import VerifiedTalmud.Catalog

namespace Talmud.PartialAcceptance
open Catalog
set_option autoImplicit false

def acceptance (p : Person) (c i : Prop) := p=«rav-sheshet» ∧ c ∧ ¬i

theorem counter (c i : Prop) (x : acceptance «rav-sheshet» c i) : ¬(c → i) ∧ ¬(¬i → ¬c) := by
  unfold acceptance at *
  grind

theorem uniform (c i : Prop) (x : c ↔ i) : ¬acceptance «rav-sheshet» c i ∧ ¬acceptance «rav-sheshet» i c := by
  unfold acceptance at *
  grind

end Talmud.PartialAcceptance
