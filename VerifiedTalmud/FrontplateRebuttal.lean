import VerifiedTalmud.Catalog

namespace Talmud.FrontplateRebuttal
open Catalog
set_option autoImplicit false

def accounts (p : Person) (w r a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (r ↔ w) ∧ a ∨ p=«shimon-bar-yochai» ∧ r ∧ ¬a

theorem sameOutcome (w r a : Prop) (x : accounts «rabbi-yehudah-b-ilai» w r a ∨ accounts «shimon-bar-yochai» w r a) : (r ∨ a) ∧ (w → r) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold accounts at *
  grind

theorem unworn (r a : Prop) (x : accounts «rabbi-yehudah-b-ilai» False r a ∨ accounts «shimon-bar-yochai» False r a) : (r ↔ ¬a) ∧ (a ↔ accounts «rabbi-yehudah-b-ilai» False r a) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold accounts at *
  grind

end Talmud.FrontplateRebuttal
