import VerifiedTalmud.Catalog

namespace Talmud.DeclinedHonors
open Catalog
set_option autoImplicit false

def warnings (p : Person) (r a b c d : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((r ∧ ¬a) ∨ (b ∧ ¬c) ∨ d)

theorem avoid (r a b c d : Prop) : ¬warnings «rav-yehudah-b-yechezkel» r a b c d ↔ (r → a) ∧ (b → c) ∧ ¬d := by
  unfold warnings at *
  grind

theorem repair (r a b c d : Prop) (_h : warnings «rav-yehudah-b-yechezkel» r a b c d) : ¬warnings «rav-yehudah-b-yechezkel» r True b True d ↔ ¬d := by
  unfold warnings at *
  grind

end Talmud.DeclinedHonors
