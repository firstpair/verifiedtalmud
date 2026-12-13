import VerifiedTalmud.Catalog

namespace Talmud.GrazingClassification
open Catalog
set_option autoImplicit false

def answer (p : Person) (a b c : Prop) := p=«shimon-bar-yochai» ∧ (a ∨ b ∨ c)

theorem force (a b c : Prop) (h : answer «shimon-bar-yochai» a b c) (x : ¬b) (y : ¬c) : a ∧ ¬answer «shimon-bar-yochai» False b c := by
  unfold answer at *
  grind

theorem speech (b c : Prop) : answer «shimon-bar-yochai» False b c ∧ ¬(b ∧ c) ↔ ¬(b ↔ c) := by
  unfold answer at *
  grind

end Talmud.GrazingClassification
