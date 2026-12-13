import VerifiedTalmud.Catalog

namespace Talmud.ApparentPriority
open Catalog
set_option autoImplicit false

def risk (p : Person) (w b d : Nat) := p=«ulla» ∧ (w<b ∧ b<d)

theorem backdate (w b d : Nat) (h : risk «ulla» w b d) : w+2≤d ∧ b-w<d-w := by
  unfold risk at *
  grind

theorem revision (w b d t : Nat) (h : risk «ulla» w b d) : ¬ risk «ulla» t b d ↔ b≤t := by
  unfold risk at *
  grind

end Talmud.ApparentPriority
