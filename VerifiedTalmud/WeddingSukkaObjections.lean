import VerifiedTalmud.Catalog
/-! 25b:7–8. DISPUTE The proposed wedding canopy in a sukkah. Compare the reasons offered for declining the arrangement. -/
namespace Talmud.WeddingSukkaObjections
open Catalog

def objection (p : Person) (traffic : Bool) := p = «rava» ∨ (p = «abaye» ∧ traffic = false)

theorem separate (t : Bool) :
    (objection «rava» t ∧ ¬objection «abaye» t) ↔ t = true := by
  simp [objection,show «abaye» ≠ «rava» by decide]

theorem together (t : Bool) :
    (objection «rava» t ∧ objection «abaye» t) ↔ t = false := by
  simp [objection,show «abaye» ≠ «rava» by decide]

end Talmud.WeddingSukkaObjections
