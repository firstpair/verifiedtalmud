import VerifiedTalmud.Catalog
/-! 28a:3–5. Keep the professional butcher fixed. The triangular sign is an example of identification. -/
namespace Talmud.FestivalMarkings
open Catalog

inductive Task where | handWeight | waterWeight | triangle deriving DecidableEq
def result (p : Person) (t : Task) : Option Bool :=
  if t = .triangle then (if p = «rav-huna» then some true else none)
  else if p = «shmuel-(amora)» then some false else none
theorem scope (t : Task) : result «shmuel-(amora)» t = some false ↔ result «rav-huna» t = none := by
  cases t <;> decide
theorem sign (t : Task) : result «rav-huna» t = some true ↔ t = .triangle := by cases t <;> decide

end Talmud.FestivalMarkings
