import VerifiedTalmud.Catalog

namespace Talmud.DaughterReserve
open Catalog

/- SOURCE: Bava Batra 140a:1.
MODELING: Rava sets aside daughters’ support to maturity and assigns the surplus to sons. Model a nonnegative fund, capping actual support at available assets. Later appreciation is excluded. -/

def sons (p : Person) (total support : Nat) := if p=rava then total-support else 0

theorem sum (n s : Nat) : min n s + sons rava n s=n := by
  simp [sons]; omega

theorem increase (n s k : Nat) : sons rava (n+k) (s+k)=sons rava n s := by
  simp [sons]; omega

end Talmud.DaughterReserve
