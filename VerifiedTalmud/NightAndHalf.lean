import VerifiedTalmud.Catalog

namespace Talmud.NightAndHalf
open Catalog

/- SOURCE: Niddah 65a:11–12.
MODELING: Test the initial report from Shimon ben Gamliel of a night and a half day. Use units in which a whole day is twice the half-day count. Leave the subsequent objection unresolved. -/

def period (p : Person) (night halfDay : Nat) := if p=«rabban-shimon-b-gamliel-(ii)» then night+halfDay else 0

theorem extra (n d : Nat) : period «rabban-shimon-b-gamliel-(ii)» n d-n=d := by
  simp [period]

theorem equal (n d : Nat) : period «rabban-shimon-b-gamliel-(ii)» n d=3*d ↔ n=2*d := by
  simp [period]; omega

end Talmud.NightAndHalf
