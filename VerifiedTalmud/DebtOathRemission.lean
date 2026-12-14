import VerifiedTalmud.Catalog

namespace Talmud.DebtOathRemission
open Catalog
set_option autoImplicit false

def paired (l d o : Prop) := ((l → d ∧ o) ∧ (¬l → ¬d ∧ ¬o))

theorem infer (l d o : Prop) (x : paired l d o) : (o ↔ d) ∧ (d ∨ o ↔ l) := by
  unfold paired at *
  grind

theorem joint (l a b c d : Prop) (x : paired l a b) (y : paired l c d) : (a ∧ d ↔ l) ∧ (a ↔ c) ∧ (b ↔ d) := by
  unfold paired at *
  grind

end Talmud.DebtOathRemission
