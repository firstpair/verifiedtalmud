import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 66a:7-8. Rav signals a reversal of the version assigning prohibition to Rabbi Meir and permission to Rabbi Yose.
MODEL: A switch chooses the corrected attribution. Test each position as permission, keeping the question of practice separate.
-/
namespace Talmud.ProsthesisReadingReversal
open Catalog

def test (v w : Person) (c : Prop) := v=«rav» ∧ (w=«rabbi-meir» ∧ c ∨ w=«rabbi-yose-b-chalafta» ∧ ¬c)

theorem criterion (c : Prop) :
    test «rav» «rabbi-meir» c ↔ ¬test «rav» «rabbi-yose-b-chalafta» c := by
  simp [test,«rav»,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (c : Prop) (x : Person) (q : x=«rabbi-meir» ∨ x=«rabbi-yose-b-chalafta») :
    test «rav» x c ↔ ¬test «rav» x (¬c) := by
  simp [test,«rav»,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ProsthesisReadingReversal
