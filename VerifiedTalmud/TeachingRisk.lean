import VerifiedTalmud.Catalog

namespace Talmud.TeachingRisk
open Catalog
set_option autoImplicit false

def exchange (p : Person) (t l : Nat) (d : Prop) := p=«rabbi-akiva» ∧ (l<t ∧ d)

theorem desire (t l : Nat) (d : Prop) (h : exchange «rabbi-akiva» t l d) (k : l>0) : t>0 ∧ ¬(d → t≤l) := by
  unfold exchange at *
  grind

theorem reverse (t l : Nat) (d : Prop) (h : exchange «rabbi-akiva» t l d) : ¬exchange «rabbi-akiva» l t d ∧ t-l>0 := by
  unfold exchange at *
  grind

end Talmud.TeachingRisk
