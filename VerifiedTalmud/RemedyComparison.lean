import VerifiedTalmud.Catalog

namespace Talmud.RemedyComparison
open Catalog
set_option autoImplicit false

def cases (p : Person) (m l : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ¬m ∧ ¬l ∨ p=«shimon-bar-yochai» ∧ m

theorem strict (m l : Prop) (x : cases «rabbi-eliezer-b-hyrcanus» m l ∨ cases «shimon-bar-yochai» m l) : ((m ∨ l) ↔ cases «shimon-bar-yochai» m l) ∧ (l → m) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «shimon-bar-yochai» := by decide
  unfold cases at *
  grind

theorem third : ¬cases «rabbi-eliezer-b-hyrcanus» False True ∧ ¬cases «shimon-bar-yochai» False True ∧ cases «shimon-bar-yochai» True True := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «shimon-bar-yochai» := by decide
  unfold cases at *
  grind

end Talmud.RemedyComparison
