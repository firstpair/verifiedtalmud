import VerifiedTalmud.Catalog
/-! 59b:2. The concern is a mistaken inference from the presence of fats on the altar. Pappa assumes alert priests. -/
namespace Talmud.OvernightVigilance
open Catalog

def errorRisk (p : Person) (onTop vigilant : Bool) :=
  p = «rav-pappa» ∧ onTop = true ∧ vigilant = false
theorem safe (top : Bool) : ¬ errorRisk «rav-pappa» top true := by simp [errorRisk]
theorem reliance (v : Bool) : (¬ errorRisk «rav-pappa» true v) ↔ v = true := by
  cases v <;> simp [errorRisk]

end Talmud.OvernightVigilance
