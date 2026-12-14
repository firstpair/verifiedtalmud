import VerifiedTalmud.Catalog

namespace Talmud.MissingFirstDrop
open Catalog
set_option autoImplicit false

def observed (p : Person) (f l r : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (r ↔ f ∨ l)

theorem underdetermined (l r : Prop) : (observed «rav-yehudah-b-yechezkel» True l r ∧ observed «rav-yehudah-b-yechezkel» False l r) ↔ l ∧ r := by
  unfold observed at *
  grind

theorem separation (f l : Prop) (h : ¬l) : (observed «rav-yehudah-b-yechezkel» f l True ↔ f) ∧ (observed «rav-yehudah-b-yechezkel» f l False ↔ ¬f) := by
  unfold observed at *
  grind

end Talmud.MissingFirstDrop
