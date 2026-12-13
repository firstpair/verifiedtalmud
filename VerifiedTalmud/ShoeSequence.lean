import VerifiedTalmud.Catalog

namespace Talmud.ShoeSequence
open Catalog
set_option autoImplicit false

def acts (p : Person) (s c v : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((v ↔ s ∧ c))

theorem repair (s c : Prop) : (acts «rav-yehudah-b-yechezkel» True c True ∧ acts «rav-yehudah-b-yechezkel» s True False) ↔ c ∧ ¬s := by
  unfold acts at *
  grind

theorem independentActs (s c : Prop) : (acts «rav-yehudah-b-yechezkel» s c False ∧ (acts «rav-yehudah-b-yechezkel» True c True ∨ acts «rav-yehudah-b-yechezkel» s True True)) ↔ ¬(s ↔ c) := by
  unfold acts at *
  grind

end Talmud.ShoeSequence
