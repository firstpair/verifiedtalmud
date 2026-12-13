import VerifiedTalmud.Catalog

namespace Talmud.SubstituteLot
open Catalog
set_option autoImplicit false

def replacement (p : Person) (l : Prop) := p=«chanan-the-egyptian» ∨ (p=«shimon-bar-yochai» ∧ ¬l)

theorem lot : replacement «chanan-the-egyptian» True ∧ replacement «chanan-the-egyptian» False ∧ ¬replacement «shimon-bar-yochai» True := by
  have distinct : «chanan-the-egyptian» ≠ «shimon-bar-yochai» := by decide
  unfold replacement at *
  grind

theorem separate (l : Prop) : (replacement «chanan-the-egyptian» l ∧ ¬replacement «shimon-bar-yochai» l) ↔ l := by
  have distinct : «chanan-the-egyptian» ≠ «shimon-bar-yochai» := by decide
  unfold replacement at *
  grind

end Talmud.SubstituteLot
