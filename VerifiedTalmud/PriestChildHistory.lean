import VerifiedTalmud.Catalog
/-! 56a:14. DISPUTE In the betrothal case where the priest lost his hearing, distinguish three stages by the child’s history. -/
namespace Talmud.PriestChildHistory
open Catalog

inductive Stage where | before | alive | died deriving DecidableEq
def eats (p : Option Person) (s : Stage) := s = .alive ∨ (p = some «rabbi-natan-habavli» ∧ s = .died)

theorem difference (s : Stage) : (eats (some «rabbi-natan-habavli») s ∧ ¬ eats none s) ↔ s = .died := by
  cases s <;> simp [eats]

theorem agreement (s : Stage) : (eats (some «rabbi-natan-habavli») s ∧ eats none s) ↔ s = .alive := by
  cases s <;> simp [eats]

end Talmud.PriestChildHistory
