import VerifiedTalmud.Catalog

namespace Talmud.FiveGrounds
open Catalog

/- SOURCE: Makkot 17b:9–11.
MODELING: Rava’s count is reinterpreted as five prohibitions, distinct from how many have explicit warnings. Assume a partition into explicit and inferred grounds only. -/

def fiveGrounds (p : Person) (direct : Nat) (inferred : Nat) := p=rava ∧ (direct+inferred=5)

theorem criterion (direct : Nat) (inferred : Nat) (h : fiveGrounds rava direct inferred) : direct=5 ↔ inferred=0 := by
  unfold fiveGrounds at *
  grind

theorem consequence (direct : Nat) (inferred : Nat) (h : 0<direct) : fiveGrounds rava (direct-1) (inferred+1) ↔ fiveGrounds rava direct inferred := by
  unfold fiveGrounds at *
  grind

end Talmud.FiveGrounds
