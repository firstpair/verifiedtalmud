import VerifiedTalmud.Catalog

namespace Talmud.DoughReplacementRisk
open Catalog
set_option autoImplicit false

def covered (p : Person) (o i r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (o ∧ (r → i))

theorem hedge (o i : Prop) : (covered «rabbi-yehudah-b-ilai» o i True ∧ covered «rabbi-yehudah-b-ilai» o i False) ↔ o ∧ i := by
  unfold covered at *
  grind

theorem only_outgoing (o i r : Prop) (x : covered «rabbi-yehudah-b-ilai» o i r) (y : ¬i) : ¬r ∧ ¬(covered «rabbi-yehudah-b-ilai» o i True) := by
  unfold covered at *
  grind

end Talmud.DoughReplacementRisk
