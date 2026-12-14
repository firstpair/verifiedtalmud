import VerifiedTalmud.Catalog

namespace Talmud.ContractRecoveryRisk
open Catalog
set_option autoImplicit false

def answer (p : Person) (w r f : Prop) := (p=«rabbi-abahu» ∧ r) ∨ (p=«rav-pappa» ∧ (w → f))

theorem protected_case (w r f : Prop) (x : answer «rabbi-abahu» w r f ∨ answer «rav-pappa» w r f) : ¬(w ∧ ¬f ∧ ¬r) := by
  have distinct : «rabbi-abahu» ≠ «rav-pappa» := by decide
  unfold answer at *
  grind

theorem diagnose (w r f : Prop) (x : answer «rabbi-abahu» w r f ∨ answer «rav-pappa» w r f) (h : w ∧ ¬f) : answer «rabbi-abahu» w r f ∧ ¬answer «rav-pappa» w r f ∧ r := by
  have distinct : «rabbi-abahu» ≠ «rav-pappa» := by decide
  unfold answer at *
  grind

end Talmud.ContractRecoveryRisk
