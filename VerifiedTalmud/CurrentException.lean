import VerifiedTalmud.Catalog

namespace Talmud.CurrentException
open Catalog
set_option autoImplicit false

def association (p : Person) (f r m : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((f ∧ r → ¬m))

theorem dispute (f r m : Prop) (x : association «rav-yehudah-b-yechezkel» f r m) (a : m ∧ f) : ¬r ∧ ¬association «rav-yehudah-b-yechezkel» f True m := by
  unfold association at *
  grind

theorem scope (f r : Prop) : (association «rav-yehudah-b-yechezkel» f r True ∧ association «rav-yehudah-b-yechezkel» f r False) ↔ ¬f ∨ ¬r := by
  unfold association at *
  grind

end Talmud.CurrentException
