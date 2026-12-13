import VerifiedTalmud.Catalog

namespace Talmud.MiraculousScript
open Catalog
set_option autoImplicit false

def letter (p : Person) (a s y : Prop) := p=«rabbi-levi» ∧ ((a → s ∧ ¬y) ∧ (¬a → y ∧ ¬s))

theorem resolve (a s y : Prop) (h : letter «rabbi-levi» a s y) : (s ↔ a) ∧ (y ↔ ¬a) := by
  unfold letter at *
  by_cases u : a <;> grind

theorem incompatible (a s y : Prop) (h : letter «rabbi-levi» a s y) : ¬letter «rabbi-levi» (¬a) s y ∧ (s ↔ ¬y) := by
  unfold letter at *
  by_cases u : a <;> grind

end Talmud.MiraculousScript
