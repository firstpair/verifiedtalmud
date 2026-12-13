import VerifiedTalmud.Catalog
/-! 8b:3-5. The four cases of the baraita together with the explanation attributed to Shmuel’s father. -/
namespace Talmud.PaschalPurposeReversal
open Catalog

def fit (inSeason own : Bool) := inSeason == own
def peaceReading (p : Person) (inSeason own : Bool) :=
  decide (p = «avuha-di-shmuel») && !inSeason && fit inSeason own

theorem outside (own : Bool) :
    peaceReading «avuha-di-shmuel» false own = true ↔ own = false := by cases own <;> decide

theorem reverse (s p : Bool) :
    fit s p ≠ fit (!s) p ∧ fit s p = fit (!s) (!p) := by cases s <;> cases p <;> decide

end Talmud.PaschalPurposeReversal
