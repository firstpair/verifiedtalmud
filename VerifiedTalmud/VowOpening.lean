import VerifiedTalmud.Catalog
/-! Nedarim 23a:6. SOURCE: Abaye's condition occurred. Rav Yosef asks
a counterfactual question. MODEL: distinguish failure to trigger the condition
from release on the basis of this particular opening. -/
namespace Talmud.VowOpening
open Catalog

def opening (judge petitioner : Person) (actual wouldVow : Bool) :=
  judge = «rav-yosef-b-chiyya» ∧ petitioner = «abaye» ∧ actual = true ∧ wouldVow = false

theorem answer (b : Bool) : opening «rav-yosef-b-chiyya» «abaye» true b ↔ b = false := by
  simp [opening]

theorem distinction (a b : Bool) (h : opening «rav-yosef-b-chiyya» «abaye» a b) : a ≠ b := by
  rw [h.2.2.1,h.2.2.2]
  decide

theorem necessary (a b : Bool) : opening «rav-yosef-b-chiyya» «abaye» a b → a = true :=
  fun h => h.2.2.1

theorem insufficient : opening «rav-yosef-b-chiyya» «abaye» true false ∧ ¬opening «rav-yosef-b-chiyya» «abaye» true true := by
  simp [answer]

end Talmud.VowOpening
