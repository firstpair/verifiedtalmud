import VerifiedTalmud.Catalog

namespace Talmud.CourtSuccession
open Catalog
set_option autoImplicit false

def deaths (p : Person) (c d n : Prop) := p=«shimon-bar-yochai» ∧ (((c ∧ ¬d) → ¬n) ∧ ((d ∧ ¬c) → n))

theorem identify (c d : Prop) (h : ¬(c ↔ d)) : (deaths «shimon-bar-yochai» c d True ↔ d) ∧ (deaths «shimon-bar-yochai» c d False ↔ c) := by
  unfold deaths at *
  grind

theorem limits (c d : Prop) : (deaths «shimon-bar-yochai» c d True ∧ deaths «shimon-bar-yochai» c d False) ↔ (c ↔ d) := by
  unfold deaths at *
  grind

end Talmud.CourtSuccession
