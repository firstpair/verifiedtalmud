import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 101a:2-3. Rabbi Shimon ben Elazar transmits praise of a timely verse after the warning about untimely banquet recitation.
MODEL: For an ordinary verse at a banquet contrast a timely recitation t implying good g with an untimely one implying harm h. Do not assume the two outcomes are logically exclusive or include the separate parody case.
-/
namespace Talmud.VerseAppropriateOccasion
open Catalog

def test (v : Person) (t g h : Prop) := v=«rabbi-shimon-b-elazar» ∧ ((t → g) ∧ (¬t → h))

theorem criterion (g h : Prop) :
    (test «rabbi-shimon-b-elazar» True g h ∨ test «rabbi-shimon-b-elazar» False g h) ↔ g ∨ h := by
  simp [test] at * <;> grind

theorem boundary (g h : Prop) :
    test «rabbi-shimon-b-elazar» True g h ∧ test «rabbi-shimon-b-elazar» False g h ↔ g ∧ h := by
  simp [test] at * <;> grind

end Talmud.VerseAppropriateOccasion
