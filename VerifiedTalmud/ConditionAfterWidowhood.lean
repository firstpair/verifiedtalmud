import VerifiedTalmud.Catalog

namespace Talmud.ConditionAfterWidowhood
open Catalog
set_option autoImplicit false

def risk (p : Person) (c l b : Prop) := p=«rabbi-akiva» ∧ (c ∧ l ∧ b)

theorem exception (c l b : Prop) (k : ¬c) : ¬risk «rabbi-akiva» c l b ∧ ¬risk «rabbi-akiva» c True True := by
  unfold risk at *
  grind

theorem distinction (c l b : Prop) (h : l) (j : b) : (risk «rabbi-akiva» c l b ↔ c) ∧ ¬risk «rabbi-akiva» c False b := by
  unfold risk at *
  grind

end Talmud.ConditionAfterWidowhood
