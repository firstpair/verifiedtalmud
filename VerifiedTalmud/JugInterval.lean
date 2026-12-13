import VerifiedTalmud.Catalog

namespace Talmud.JugInterval
open Catalog
set_option autoImplicit false

def elapsed (p : Person) (t o f d : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (o+f+d≤t)

theorem last (t o f d : Nat) (h : o+f≤t) : elapsed «rabban-shimon-b-gamliel-(ii)» t o f d ↔ d≤t-(o+f) := by
  unfold elapsed at *
  grind

theorem compare (t o f d a b : Nat) : (a+b+d≤t ∧ ¬elapsed «rabban-shimon-b-gamliel-(ii)» t o f d) ↔ a+b≤t-d ∧ d≤t ∧ t<o+f+d := by
  unfold elapsed at *
  grind

end Talmud.JugInterval
