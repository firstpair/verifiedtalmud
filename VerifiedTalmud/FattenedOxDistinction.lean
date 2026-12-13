import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 16a:9. The proposal asks whether the Sages’ objection to the other animal depends on its usual destination.
MODEL: Test the proposed distinction alone. Treat ordinary destination for slaughter as sufficient to remove that objection, without resolving sale or positing a final ruling.
-/
namespace Talmud.FattenedOxDistinction
open Catalog

def test (s o : Prop) := s → ¬o

theorem criterion (s : Prop) :
    test s True ∧ test s False ↔ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s o : Prop) (q : test s o) (h : o) :
    ¬s ∧ ¬test (¬s) o := by
  simp [test] at * <;> grind

end Talmud.FattenedOxDistinction
