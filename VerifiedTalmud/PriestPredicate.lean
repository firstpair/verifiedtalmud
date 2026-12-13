import VerifiedTalmud.Catalog

namespace Talmud.PriestPredicate
open Catalog
set_option autoImplicit false

def illustration (p : Person) (c r : Prop) := p=«rav-shesha-b-rav-idi» ∧ c ∧ ¬r

theorem counter (c r : Prop) (x : illustration «rav-shesha-b-rav-idi» c r) : ¬(c → r) ∧ ¬(¬r → ¬c) := by
  unfold illustration at *
  grind

theorem scope (c r : Prop) (x : illustration «rav-shesha-b-rav-idi» c r) (s : Prop) : (c ∧ s → r) ↔ ¬s := by
  unfold illustration at *
  grind

end Talmud.PriestPredicate
