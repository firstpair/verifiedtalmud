import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:7:2. Rabbi Yudan’s treatment of grapes in Syria distinguishes an isolated orlah vineyard from a competing vineyard.
MODEL: Use the Hebrew second vineyard example where English repeats the later vegetable case. Compare his cited intermediate position with the opening reading and leave the following stricter objection separate.
-/
namespace Talmud.SyrianGrapeAlternatives
open Catalog

def test (v : Person) (a s n : Prop) := v=«rabbi-yudan» ∧ (s ∧ (¬a ∨ n))

theorem criterion (s n : Prop) :
    test «rabbi-yudan» False s n ∧ ¬test «rabbi-yudan» True s n ↔ s ∧ ¬n := by
  simp [test] at * <;> grind

theorem boundary (a s n : Prop) (q : ¬test «rabbi-yudan» a s n) :
    test «rabbi-yudan» a s True ↔ a ∧ s ∧ ¬n := by
  simp [test] at * <;> grind

end Talmud.SyrianGrapeAlternatives
