import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 79a:3. Rabbi Eliezer compares misplaced intention to mistiming while Rabbi Yehoshua compares it to a blemish.
MODEL: Represent the two initial analogies as requiring the loaf status to match the selected precedent. Distinguish the two arguments from any later retraction.
-/
namespace Talmud.LoafAnalogyAnchors
open Catalog

def test (v : Person) (t b o : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (o ↔ t) ∨ v=«rabbi-yehoshua-b-hananyah» ∧ (o ↔ b)

theorem criterion (t b o : Prop) (q : test «rabbi-eliezer-b-hyrcanus» t b o) :
    test «rabbi-yehoshua-b-hananyah» t b o ↔ (t ↔ b) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (o : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» True False o ↔ ¬test «rabbi-yehoshua-b-hananyah» True False o) ∧ (test «rabbi-eliezer-b-hyrcanus» True False o ↔ test «rabbi-yehoshua-b-hananyah» True False (¬o)) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.LoafAnalogyAnchors
