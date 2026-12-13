import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 114b:16. Rava distinguishes a report of death in bed during war from a report in famine requiring burial testimony.
MODEL: Compare reports without independent witnesses. Limit wartime reports to the two causes contrasted and hold other conditions constant.
-/
namespace Talmud.TwoEmergencyReports
open Catalog

def test (v : Person) (famine bed burial : Prop) := v=«rava» ∧ ((famine ∧ burial) ∨ (¬famine ∧ bed))

theorem criterion (b : Prop) :
    test «rava» False b False ∧ ¬test «rava» True b False ↔ b := by
  simp [test] at * <;> grind

theorem boundary (b u : Prop) :
    (test «rava» True b u ↔ test «rava» False b u) ↔ (b ↔ u) := by
  simp [test] at * <;> grind

end Talmud.TwoEmergencyReports
