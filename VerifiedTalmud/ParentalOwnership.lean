import VerifiedTalmud.Catalog

namespace Talmud.ParentalOwnership
open Catalog
set_option autoImplicit false

def theft (p : Person) (f m o : Prop) := p=«rabbi-yose-b-yehudah» ∧ (f ∧ m ∧ o)

theorem difference (f m o : Prop) : (f ∧ o ∧ ¬theft «rabbi-yose-b-yehudah» f m o) ↔ f ∧ o ∧ ¬m := by
  unfold theft at *
  grind

theorem move (f m : Prop) : (theft «rabbi-yose-b-yehudah» f m True ∧ ¬theft «rabbi-yose-b-yehudah» f m False) ↔ f ∧ m := by
  unfold theft at *
  grind

end Talmud.ParentalOwnership
