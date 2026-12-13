import VerifiedTalmud.Catalog

namespace Talmud.ForgivenessRows
open Catalog

/- SOURCE: Yoma 87a:12–13.
MODELING: Hisda’s three rows compared with ten at a grave, counting places. Distinguish that count from the separate limit on requests. -/

def rows (p : Person) (a : Nat) (b : Nat) (c : Nat) := p=«rav-chisda» ∧ a=3 ∧ b=3 ∧ c=3

def limited (p : Person) (attempts : Nat) := p=«rabbi-yose-b-chanina» ∧ attempts≤3

theorem oneShort (a : Nat) (b : Nat) (c : Nat) : rows «rav-chisda» a b c → a+b+c+1=10 := by
  unfold rows at *
  grind

theorem remainingRequests (attempts : Nat) : limited «rabbi-yose-b-chanina» (attempts+1) ∧ ¬limited «rabbi-yose-b-chanina» (attempts+2) ↔ attempts=2 := by
  unfold limited at *
  grind

end Talmud.ForgivenessRows
