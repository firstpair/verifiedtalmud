import VerifiedTalmud.Catalog

namespace Talmud.RememberedYears
open Catalog
set_option autoImplicit false

def milestones (p : Person) (b j r d : Nat) := p=«rava» ∧ (r=b+70 ∧ d=j+70)

theorem separate (b j r d : Nat) (x : milestones «rava» b j r d) (y : b<j) : r<d ∧ d-r=j-b := by
  unfold milestones at *
  grind

theorem conflict (b j r d : Nat) (x : milestones «rava» b j r d) : r=d ↔ b=j := by
  unfold milestones at *
  grind

end Talmud.RememberedYears
