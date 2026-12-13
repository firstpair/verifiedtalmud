import VerifiedTalmud.Catalog

namespace Talmud.MilkDisagreement
open Catalog
set_option autoImplicit false

def timing (p : Person) (l y : Prop) := p=«rabbi-meir» ∧ l ∨ p=«rabbi-yose-b-chalafta» ∧ y

theorem reverse (l y : Prop) : (timing «rabbi-meir» l y ∧ ¬timing «rabbi-yose-b-chalafta» l y) ↔ l ∧ ¬y := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold timing at *
  grind

theorem contrast (l y : Prop) : (¬timing «rabbi-meir» l y ∧ timing «rabbi-yose-b-chalafta» l y) ↔ ¬l ∧ y := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold timing at *
  grind

end Talmud.MilkDisagreement
