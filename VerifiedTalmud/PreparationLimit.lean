import VerifiedTalmud.Catalog

namespace Talmud.PreparationLimit
open Catalog
set_option autoImplicit false

def preparation (p : Person) (i a t : Prop) := p=«rav-pappa» ∧ (i ∧ (a → t))

theorem exemption (i a : Prop) : (preparation «rav-pappa» i a False ∧ ¬(i ∧ False)) ↔ i ∧ ¬a := by
  unfold preparation at *
  grind

theorem change (i a t : Prop) : (preparation «rav-pappa» i a True ∧ ¬preparation «rav-pappa» i a t) ↔ i ∧ a ∧ ¬t := by
  unfold preparation at *
  grind

end Talmud.PreparationLimit
