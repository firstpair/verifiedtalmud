import VerifiedTalmud.Catalog

namespace Talmud.MountainDomain
open Catalog
set_option autoImplicit false

def domains (p : Person) (s o b : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((s → o) ∧ b)

theorem counter (s o b : Prop) (x : domains «rabbi-shimon-b-lakish» s o b) (h : ¬o) : ¬s ∧ ¬(b → s) := by
  unfold domains at *
  grind

theorem extent (s b : Prop) : (domains «rabbi-shimon-b-lakish» s False b ∧ domains «rabbi-shimon-b-lakish» s True b) ↔ ¬s ∧ b := by
  unfold domains at *
  grind

end Talmud.MountainDomain
