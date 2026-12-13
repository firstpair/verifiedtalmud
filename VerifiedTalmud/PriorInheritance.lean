import VerifiedTalmud.Catalog

namespace Talmud.PriorInheritance
open Catalog
set_option autoImplicit false

def analogy (p : Person) (t m : Nat) := p=«rabban-gamliel» ∧ t<m

theorem earlier (t m k : Nat) (h : analogy «rabban-gamliel» t m) : analogy «rabban-gamliel» (t+k) m ↔ k<m-t := by
  unfold analogy at *
  grind

theorem betrothal (t b m : Nat) (x : b<t) (y : t<m) : analogy «rabban-gamliel» b m ∧ analogy «rabban-gamliel» t m ∧ ¬analogy «rabban-gamliel» m t := by
  unfold analogy at *
  grind

end Talmud.PriorInheritance
