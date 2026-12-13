import VerifiedTalmud.Catalog

namespace Talmud.FestivalUniformity
open Catalog
set_option autoImplicit false

def uniform (p : Person) (m w s : Prop) := p=«shimon-bar-yochai» ∧ ((m → w ∧ s) ∧ (¬m → ¬w ∧ ¬s))

theorem later (m w s : Prop) (h : uniform «shimon-bar-yochai» m w s) : w ↔ s := by
  unfold uniform at *
  grind

theorem recover (m w s : Prop) (h : uniform «shimon-bar-yochai» m w s) (x : s ∨ w) : m ∧ w ∧ s := by
  unfold uniform at *
  grind

end Talmud.FestivalUniformity
