import VerifiedTalmud.Catalog

namespace Talmud.ImmediateSeeds
open Catalog
set_option autoImplicit false

def uses (p : Person) (f h s : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (f ∧ h ∧ s)

theorem challenge (f h s : Prop) : (f ∧ h ∧ ¬ uses «rav-yehudah-b-yechezkel» f h s) ↔ f ∧ h ∧ ¬s := by
  unfold uses at *
  grind

theorem answer (f h : Prop) : (uses «rav-yehudah-b-yechezkel» f h True ∧ ¬ uses «rav-yehudah-b-yechezkel» f h False) ↔ f ∧ h := by
  unfold uses at *
  grind

end Talmud.ImmediateSeeds
