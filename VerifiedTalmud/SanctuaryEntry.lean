import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryEntry
open Catalog
set_option autoImplicit false

def invalid (p : Person) (a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∨ p=«shimon-bar-yochai» ∧ a

theorem gap (a : Prop) : invalid «rabbi-eliezer-b-hyrcanus» a ∧ ¬invalid «shimon-bar-yochai» a ↔ ¬a := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «shimon-bar-yochai» := by decide
  unfold invalid at *
  grind

theorem agreement (a : Prop) : (invalid «rabbi-eliezer-b-hyrcanus» a ↔ invalid «shimon-bar-yochai» a) ↔ a := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «shimon-bar-yochai» := by decide
  unfold invalid at *
  grind

end Talmud.SanctuaryEntry
