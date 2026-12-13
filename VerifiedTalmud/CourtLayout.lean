import VerifiedTalmud.Catalog

namespace Talmud.CourtLayout
open Catalog
set_option autoImplicit false

def tent (p : Person) (l w : Nat) := p=«abaye» ∧ (50+l+20=100 ∧ 20+w+20=50)

theorem dimensions (l w : Nat) (h : tent «abaye» l w) : l=30 ∧ w=10 ∧ l=3*w := by
  unfold tent at *
  grind

theorem displacement (l w k : Nat) (h : tent «abaye» l w) (x : 50+k+l+20≤100 ∨ 20+k+w+20≤50) : k=0 := by
  unfold tent at *
  grind

end Talmud.CourtLayout
