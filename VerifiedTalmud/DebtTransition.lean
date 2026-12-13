import VerifiedTalmud.Catalog

namespace Talmud.DebtTransition
open Catalog
set_option autoImplicit false

def cancel (p : Person) (l d : Prop) := p=«rabbi-yirmeyah» ∧ (l ∧ ¬d)

theorem reversal (l d : Prop) : (cancel «rabbi-yirmeyah» l d ∨ cancel «rabbi-yirmeyah» d l) ↔ (l ↔ ¬d) := by
  unfold cancel at *
  grind

theorem prior (l d : Prop) (h : l ↔ ¬d) : (cancel «rabbi-yirmeyah» l d ↔ l) ∧ (cancel «rabbi-yirmeyah» d l ↔ d) := by
  unfold cancel at *
  grind

end Talmud.DebtTransition
