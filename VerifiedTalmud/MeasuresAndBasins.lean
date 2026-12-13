import VerifiedTalmud.Catalog
/-! 88a:5–6. Limit attention to intact liquid vessels in the proper place. -/
namespace Talmud.MeasuresAndBasins
open Catalog

def sanctifies (p : Person) (basin dry : Bool) := p = «shmuel-(amora)» ∧ (basin = true ∨ dry = false)
theorem dryCase (b : Bool) : sanctifies «shmuel-(amora)» b true ↔ b = true := by simp [sanctifies]
theorem discrepancy (b d : Bool) :
    (sanctifies «shmuel-(amora)» b d ∧ ¬ d = false) ↔ b = true ∧ d = true := by
  cases b <;> cases d <;> simp [sanctifies]

end Talmud.MeasuresAndBasins
