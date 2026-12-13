import VerifiedTalmud.Catalog

namespace Talmud.FieldDelegation
open Catalog
set_option autoImplicit false

def evidence (p : Person) (s a : Prop) := p=«rav-nachman-b-yaakov» ∧ s ∧ ¬a

theorem identify (s a : Prop) (a1 : evidence «rav-nachman-b-yaakov» s a) : ¬evidence «rav-nachman-b-yaakov» s (¬a) ∧ ¬evidence «rav-nachman-b-yaakov» (¬s) a := by
  unfold evidence at *
  grind

theorem scope (s a : Prop) (x : ¬evidence «rav-nachman-b-yaakov» s a) : (s → a) ∧ (¬a → ¬s) := by
  unfold evidence at *
  grind

end Talmud.FieldDelegation
