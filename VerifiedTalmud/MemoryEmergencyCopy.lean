import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 18b:13-15. Rabbi Meir’s exceptional copying is distinguished from Rav Hananel’s equally strong memory by urgent need.
MODEL: Test an emergency exception in the absence of a written exemplar. Hold memory competence as a necessary common condition and ask what further fact explains the contrast.
-/
namespace Talmud.MemoryEmergencyCopy
open Catalog

def test (v w : Person) (m a b : Prop) := v=«rabbi-meir» ∧ w=«rav-chananel» ∧ (m ∧ a ∧ ¬(m ∧ b))

theorem criterion (m a b : Prop) (q : test «rabbi-meir» «rav-chananel» m a b) :
    a ∧ ¬b ∧ ¬test «rabbi-meir» «rav-chananel» m b a := by
  simp [test,«rabbi-meir»,«rav-chananel»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-meir» «rav-chananel» True a b ∨ test «rabbi-meir» «rav-chananel» True b a ↔ (a ↔ ¬b) := by
  simp [test,«rabbi-meir»,«rav-chananel»] at * <;> grind

end Talmud.MemoryEmergencyCopy
