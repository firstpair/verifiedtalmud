import VerifiedTalmud.Catalog

namespace Talmud.PriorMarriage
open Catalog
set_option autoImplicit false

def liability (p : Person) (l b a : Prop) := p=«shimon-bar-yochai» ∧ ((b ↔ ¬l) ∧ (a ↔ l))

theorem exclusive (l b a : Prop) (h : liability «shimon-bar-yochai» l b a) : (a ∨ b) ∧ ¬(a ∧ b) := by
  unfold liability at *
  grind

theorem reverseOrder (l b a c d : Prop) (h : liability «shimon-bar-yochai» l b a) (k : liability «shimon-bar-yochai» (¬l) c d) : (b ↔ d) ∧ (a ↔ c) := by
  unfold liability at *
  grind

end Talmud.PriorMarriage
