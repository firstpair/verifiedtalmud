import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 20a:5. Rabbi Yirmeya reads the described form as an additional valid form against the proposed exclusion.
MODEL: Hold all other ritual conditions fixed. Take the two specified forms as alternatives. Compare the inclusive reading with the first form alone.
-/
namespace Talmud.InclusiveRiteReading
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yirmeyah» ∧ (a ∨ b)

theorem criterion (a b : Prop) :
    (test «rabbi-yirmeyah» a b ∧ ¬a) ↔ b ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (q : test «rabbi-yirmeyah» a b) :
    (test «rabbi-yirmeyah» (¬a) (¬b) ↔ ¬(a ↔ b)) := by
  simp [test] at * <;> grind

end Talmud.InclusiveRiteReading
