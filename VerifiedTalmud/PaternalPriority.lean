import VerifiedTalmud.Catalog

namespace Talmud.PaternalPriority
open Catalog

/- SOURCE: Bava Batra 109a:8.
MODELING: Ishmael son of Yose’s proposed ordering places daughter before father and father before brother. Assume no son and represent precedence by smaller ranks. -/

def paternalPriority (p : Person) (daughter : Nat) (father : Nat) (brother : Nat) := p=«rabbi-yishmael-b-yose» ∧ (daughter<father ∧ father<brother)

theorem criterion (daughter : Nat) (father : Nat) (brother : Nat) (h : paternalPriority «rabbi-yishmael-b-yose» daughter father brother) : daughter+2≤brother := by
  unfold paternalPriority at *
  grind

theorem consequence (daughter : Nat) (father : Nat) (brother : Nat) (h : brother=daughter+2) : paternalPriority «rabbi-yishmael-b-yose» daughter father brother ↔ father=daughter+1 := by
  unfold paternalPriority at *
  grind

end Talmud.PaternalPriority
