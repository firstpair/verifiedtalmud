import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:17. Rav Ashi distinguishes extant movables from land because collection is still required.
MODEL: Compare a test accepting present availability with a stricter reading requiring no remaining collection. Model only the proposed land analogy, without identifying the other speaker beyond the passage.
-/
namespace Talmud.MovableAdmissionTest
open Catalog

def test (v : Person) (a c : Prop) := v=«rav-ashi» ∧ (a ∧ ¬c)

theorem criterion (a c : Prop) :
    a ∧ ¬test «rav-ashi» a c ↔ a ∧ c := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    (test «rav-ashi» a c ↔ test «rav-ashi» a (¬c)) ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.MovableAdmissionTest
