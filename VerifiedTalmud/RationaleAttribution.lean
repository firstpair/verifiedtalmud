import VerifiedTalmud.Catalog

namespace Talmud.RationaleAttribution
open Catalog
set_option autoImplicit false

def assignment (p : Person) (a b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ a ∧ ¬b ∨ p=«shimon-bar-yochai» ∧ b ∧ ¬a

theorem collision (a b : Prop) (x : assignment «rabbi-yehudah-b-ilai» a b ∨ assignment «shimon-bar-yochai» a b) : (a ↔ ¬b) ∧ ¬(assignment «rabbi-yehudah-b-ilai» a b ∧ assignment «shimon-bar-yochai» a b) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold assignment at *
  grind

theorem change (a b c d : Prop) (x : assignment «rabbi-yehudah-b-ilai» a b) (y : assignment «shimon-bar-yochai» c d) : ¬(a ↔ c) ∧ ¬(b ↔ d) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold assignment at *
  grind

end Talmud.RationaleAttribution
