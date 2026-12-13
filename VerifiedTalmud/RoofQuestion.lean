import VerifiedTalmud.Catalog

namespace Talmud.RoofQuestion
open Catalog
set_option autoImplicit false

def evidence (p : Person) (a b c : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (a ∧ ¬b ∧ (b → c) ∧ (c → a))

theorem undecided (a b : Prop) : (evidence «rav-yehudah-b-yechezkel» a b True ∧ evidence «rav-yehudah-b-yechezkel» a b False) ↔ a ∧ ¬b := by
  unfold evidence at *
  grind

theorem bridge (a b c : Prop) (x : evidence «rav-yehudah-b-yechezkel» a b c) : ((c → b) ↔ ¬c) ∧ ((a → c) ↔ c) ∧ ¬((c → b) ∧ (a → c)) := by
  unfold evidence at *
  grind

end Talmud.RoofQuestion
