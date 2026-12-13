import VerifiedTalmud.Catalog

namespace Talmud.StreakEvidence
open Catalog
set_option autoImplicit false

def evidence (p : Person) (b w k : Prop) := p=«rava» ∧ (k → b) ∨ p=«rav-ashi» ∧ (k ↔ ¬w)

theorem infer (b w k : Prop) (x : evidence «rava» b w k) (y : evidence «rav-ashi» b w k) (z : ¬w) : b ∧ k := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold evidence at *
  grind

theorem negative (b w k : Prop) (x : evidence «rava» b w k) (y : evidence «rav-ashi» b w k) (z : ¬b) : w ∧ ¬k := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold evidence at *
  grind

end Talmud.StreakEvidence
