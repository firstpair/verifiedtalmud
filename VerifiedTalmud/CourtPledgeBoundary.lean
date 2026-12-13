import VerifiedTalmud.Catalog
/-! 113a:7–8. Test Shmuel’s reading of the Mishnah about collection of collateral from a debtor. -/
namespace Talmud.CourtPledgeBoundary
open Catalog

def allows (p : Person) (court inside : Bool) := p = «shmuel-(amora)» ∧ court = true ∧ inside = false
theorem courtMatters (i : Bool) :
    (allows «shmuel-(amora)» true i ∧ ¬ allows «shmuel-(amora)» false i) ↔ i = false := by simp [allows]
theorem home (agent : Bool) : ¬ allows «shmuel-(amora)» agent true := by simp [allows]

end Talmud.CourtPledgeBoundary
