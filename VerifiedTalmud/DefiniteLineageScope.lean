import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75a:10. Rav adopts Rabbi Eliezer’s ruling and Shmuel invokes Hillel’s broader teaching.
MODEL: Consider only the questioned classes within the teaching. Use two flags for definite status. A positive result records support from the respective reported position, not general marriage eligibility.
-/
namespace Talmud.DefiniteLineageScope
open Catalog

def test (v : Person) (a b : Prop) := v=«rav» ∧ a ∧ b ∨ v=«shmuel-(amora)»

theorem criterion (a b : Prop) :
    (test «shmuel-(amora)» a b ∧ ¬test «rav» a b) ↔ ¬a ∨ ¬b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rav» True b ∧ test «rav» a True ∧ ¬test «rav» a b) ↔ False := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DefiniteLineageScope
