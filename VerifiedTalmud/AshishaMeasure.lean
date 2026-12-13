import VerifiedTalmud.Catalog

namespace Talmud.AshishaMeasure
open Catalog

/- SOURCE: Pesachim 36b:14–15.
MODELING: David’s distribution of one ashisha each. Hanan bar Abba reads one sixth of an ephah, Shmuel a vessel of wine. Count only flour attributable to this item, excluding the separate bread. No equating Hanan bar Abba with Hanan bar Rava. -/

def flour (host : Person) (wine : Bool) (n : Nat) := if host=«king-david» ∧ wine=false then n else 0
def wineReading (p : Person) := decide (p=«shmuel-(amora)»)

theorem groups (n : Nat) : flour «king-david» false (6*n) / 6 = n := by
  simp [flour]

theorem gap (n : Nat) : flour «king-david» false n - flour «king-david» (wineReading «shmuel-(amora)») n=n := by
  simp [flour,wineReading]

end Talmud.AshishaMeasure
