import VerifiedTalmud.Catalog
/-! 9:5:1–2. DISPUTE The first and last assessments coincide. Nehemiah gives precedence to the intervening assessment. Model only the competition of assessments. -/
namespace Talmud.MiddleAssessmentWeight
open Catalog

def controls (p : Option Person) (outer middle : Bool) :=
  if p = some «rabbi-nehemiyah» then middle else outer

theorem split (a b : Bool) : controls (some «rabbi-nehemiyah») a b ≠ controls none a b ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem improvement (a b : Bool) :
    (controls none a b = true ∧ controls (some «rabbi-nehemiyah») a b = false) ↔
    a = true ∧ b = false := by simp [controls]

end Talmud.MiddleAssessmentWeight
