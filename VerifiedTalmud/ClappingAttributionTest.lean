import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 5:2:9. Rabbi Jonah’s report of elders using the backs of their hands identifies the view distinguishing the two methods.
MODEL: Model the attribution only if the observed practice counts as approved. Contrast blanket prohibition and the exception, keeping the later story distinct.
-/
namespace Talmud.ClappingAttributionTest
open Catalog

def test (v : Person) (a p b : Prop) := v=«rabbi-yonah» ∧ ((a → p ∧ b))

theorem criterion (a b : Prop) :
    test «rabbi-yonah» a True b ∧ test «rabbi-yonah» a False b ↔ ¬a := by
  simp [test] at * <;> grind

theorem boundary (a p b : Prop) (q : test «rabbi-yonah» a p b) (k : a) :
    p ∧ ¬test «rabbi-yonah» a p (¬b) := by
  simp [test] at * <;> grind

end Talmud.ClappingAttributionTest
