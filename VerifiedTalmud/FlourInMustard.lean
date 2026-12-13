import VerifiedTalmud.Catalog
/-! 40b:13–17. DISTINCTION Compare the immediate dispositions for the two mixtures in the corroborating teaching. -/
namespace Talmud.FlourInMustard
open Catalog

def burn (p : Person) (mustard : Bool) := p = «rabbi-meir» ∨ mustard = false

theorem disagreement (other : Person) (h : other ≠ «rabbi-meir») (m : Bool) :
    (burn «rabbi-meir» m ∧ ¬burn other m) ↔ m = true := by simp [burn,h]

theorem common (other : Person) (h : other ≠ «rabbi-meir») (m : Bool) :
    (burn «rabbi-meir» m ∧ burn other m) ↔ m = false := by simp [burn,h]

end Talmud.FlourInMustard
