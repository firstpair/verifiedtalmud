import VerifiedTalmud.Catalog

namespace Talmud.SuccessionDistance
open Catalog

/- SOURCE: Bava Batra 108b:3–5.
MODELING: Represent proximity by lower rank. The father precedes the brother but the son precedes the father. Compare only those three. -/

def successionDistance (son : Nat) (father : Nat) (brother : Nat) := son<father ∧ father<brother

theorem criterion (son : Nat) (father : Nat) (brother : Nat) (h : successionDistance son father brother) : son+2≤brother := by
  unfold successionDistance at *
  grind

theorem consequence (son : Nat) (father : Nat) (brother : Nat) (h : successionDistance son father brother) (u : brother=son+2) : father=son+1 := by
  unfold successionDistance at *
  grind

end Talmud.SuccessionDistance
