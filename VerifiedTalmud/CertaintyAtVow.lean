import VerifiedTalmud.Catalog

namespace Talmud.CertaintyAtVow
open Catalog
set_option autoImplicit false

def explicitness (p : Person) (c d e n : Prop) := p=«rabbi-tarfon» ∧ ((e → c) ∧ (n → d))

theorem neither (c d e n : Prop) (x : explicitness «rabbi-tarfon» c d e n) (h : ¬c ∧ ¬d) : ¬(e ∨ n) := by
  unfold explicitness at *
  grind

theorem at_least_one (c d : Prop) : (∀ e n : Prop, explicitness «rabbi-tarfon» c d e n → ¬(e ∧ n)) ↔ ¬(c ∧ d) := by
  unfold explicitness at *
  constructor
  · intro h
    exact h c d ⟨rfl,id,id⟩
  · grind

end Talmud.CertaintyAtVow
