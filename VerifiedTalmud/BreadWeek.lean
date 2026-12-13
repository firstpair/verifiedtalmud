import VerifiedTalmud.Catalog

namespace Talmud.BreadWeek
open Catalog

/- SOURCE: Pesachim 47a:1–4.
MODELING: Use the shewbread calendar with zero to two ordinary Festival days preceding Sabbath. Apply the report through Gamliel about overriding a Festival, excluding the fast. Count baking day as day one. -/

def baked (r : Person) (scheduled actual : Nat) := r=«rabban-shimon-b-gamliel-(ii)» ∧ actual=scheduled
def ordinary (scheduled blocked actual : Nat) := actual+blocked=scheduled

theorem gap (s d a b e : Nat) (h : baked «rabban-shimon-b-gamliel-(ii)» s a) (k : ordinary s d b) (j : s≤e) : e-b=(e-a)+d := by
  unfold baked ordinary at *
  grind

theorem boundary (s a b : Nat) (h : baked «rabban-shimon-b-gamliel-(ii)» s a) (k : ordinary s 2 b) : (s+8)-b+1=11 ∧ (s+8)-a+1=9 := by
  unfold baked ordinary at *
  grind

end Talmud.BreadWeek
