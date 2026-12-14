import VerifiedTalmud.Catalog

namespace Talmud.GourdAgreement
open Catalog
set_option autoImplicit false

def positions (p : Person) (w s : Prop) := (p=«shimon-bar-yochai» ∧ ¬s) ∨ (p=«rabbi-chiyya» ∧ (s ↔ ¬w))

theorem resolve (w s r : Prop) (x : positions «shimon-bar-yochai» w s) (y : positions «rabbi-chiyya» w r) : ((s ↔ r) ↔ w) ∧ (w → ¬(s ∨ r)) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-chiyya» := by decide
  unfold positions at *
  grind

theorem pair (w s : Prop) : (positions «shimon-bar-yochai» w s ∧ positions «rabbi-chiyya» w s) ↔ w ∧ ¬s := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-chiyya» := by decide
  unfold positions at *
  grind

end Talmud.GourdAgreement
