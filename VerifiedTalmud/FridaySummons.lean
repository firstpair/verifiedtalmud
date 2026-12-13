import VerifiedTalmud.Catalog

namespace Talmud.FridaySummons
open Catalog
set_option autoImplicit false

def summons (p : Person) (f a : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (¬f ∧ a)

theorem later (f a : Prop) (x : summons «rav-yehudah-b-yechezkel» f a) : a ∧ ¬summons «rav-yehudah-b-yechezkel» (¬f) a := by
  unfold summons at *
  grind

theorem distinction (f : Prop) : (summons «rav-yehudah-b-yechezkel» f True ∧ ¬summons «rav-yehudah-b-yechezkel» f False) ↔ ¬f := by
  unfold summons at *
  grind

end Talmud.FridaySummons
