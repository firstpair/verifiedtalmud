import VerifiedTalmud.Catalog

namespace Talmud.LoomAnnualFigures
open Catalog
set_option autoImplicit false

def output (p : Person) (y f a : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (f=2*y*72*24 ∧ a=2*y*40*20)

theorem ratio (y f a : Nat) (h : output «rabban-shimon-b-gamliel-(ii)» y f a) : 25 * f = 54 * a := by
  unfold output at *
  grind

theorem compare (y f a z g b : Nat) (h : output «rabban-shimon-b-gamliel-(ii)» y f a) (k : output «rabban-shimon-b-gamliel-(ii)» z g b) : (a < b ↔ f+3456 ≤ g) := by
  unfold output at *
  grind

end Talmud.LoomAnnualFigures
