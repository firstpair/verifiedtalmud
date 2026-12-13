import VerifiedTalmud.Catalog

namespace Talmud.ExileGrounds
open Catalog
set_option autoImplicit false

def reading (p : Person) (e l s : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((e → l) ∧ (l → ¬s))

theorem exile (e l s : Prop) (x : reading «rav-yehudah-b-yechezkel» e l s) (h : s) : ¬l ∧ ¬e := by
  unfold reading at *
  grind

theorem converse (s : Prop) : (reading «rav-yehudah-b-yechezkel» False True s ∧ reading «rav-yehudah-b-yechezkel» True True s) ↔ ¬s := by
  unfold reading at *
  grind

end Talmud.ExileGrounds
