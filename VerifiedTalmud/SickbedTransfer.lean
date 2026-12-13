import VerifiedTalmud.Catalog

namespace Talmud.SickbedTransfer
open Catalog
set_option autoImplicit false

/- A completed writing plus delivery is one route. The other route
   stands for the reported equivalent effect on the giver's death. -/
def binds (p : Person) (written delivered instruction sameIllness : Prop) :=
  (written ∧ delivered) ∨ (p = «rav» ∧ instruction ∧ sameIllness)

theorem decisive (w d i : Prop) :
    binds «rav» w d i True ∧ ¬binds «rav» w d i False ↔
      i ∧ ¬(w ∧ d) := by
  unfold binds
  grind

theorem no_general_substitute (w d : Prop) :
    (∀ outcome, binds «rav» w d True outcome) ↔ w ∧ d := by
  unfold binds
  constructor
  · intro h; simpa using h False
  · intro h _; exact .inl h

end Talmud.SickbedTransfer
