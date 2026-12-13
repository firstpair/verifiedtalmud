import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:1:2. Judah bar Abba’s testimony about repudiation leads to a dispute about its scope between the two schools.
MODEL: Model both readings as readings of the testimony. Hold the other conditions fixed and distinguish betrothal from completed marriage.
-/
namespace Talmud.RepudiationTestimony
open Catalog

def test (v : Person) (broad betrothed married : Prop) := v=«rebbi-yehudah-b-abba» ∧ (betrothed ∨ broad ∧ married)

theorem criterion (b m : Prop) :
    test «rebbi-yehudah-b-abba» True b m ∧ ¬test «rebbi-yehudah-b-abba» False b m ↔ m ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b m : Prop) :
    (∀ x, test «rebbi-yehudah-b-abba» x b m) ↔ b := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h x
    simp [test,h]

end Talmud.RepudiationTestimony
