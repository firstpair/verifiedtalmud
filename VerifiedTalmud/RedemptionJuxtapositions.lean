import VerifiedTalmud.Catalog

namespace Talmud.RedemptionJuxtapositions
open Catalog
set_option autoImplicit false

def freedom (p : Person) (s k : Prop) := s ∨ (p=«rabbi-yose-hagelili» ∧ k) ∨ (p=«rabbi-akiva» ∧ ¬k)

theorem shared (s k : Prop) : (freedom «rabbi-yose-hagelili» s k ∧ freedom «rabbi-akiva» s k) ↔ s := by
  have distinct : «rabbi-yose-hagelili» ≠ «rabbi-akiva» := by decide
  unfold freedom at *
  grind

theorem external (s k : Prop) (h : ¬s) : (freedom «rabbi-yose-hagelili» s k ↔ ¬freedom «rabbi-akiva» s k) ∧ (freedom «rabbi-akiva» s k ↔ ¬k) := by
  have distinct : «rabbi-yose-hagelili» ≠ «rabbi-akiva» := by decide
  unfold freedom at *
  grind

end Talmud.RedemptionJuxtapositions
