import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 13b:29. Rabbi Meir and Rabbi Yehuda distinguish initiating and responding in the middle of a paragraph.
MODEL: Use f for fear, h for honor and r for response. Assume permission on the stronger ground of fear for a reply. The separate rule between paragraphs is outside this model.
-/
namespace Talmud.ShemaMiddleResponse
open Catalog

def test (v : Person) (f h r : Prop) := (v=«rabbi-meir» ∧ f) ∨ (v=«rabbi-yehudah-b-ilai» ∧ (f ∨ h ∧ r))

theorem criterion (f h r : Prop) :
    test «rabbi-yehudah-b-ilai» f h r ∧ ¬test «rabbi-meir» f h r ↔ ¬f ∧ h ∧ r := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f h : Prop) :
    (test «rabbi-yehudah-b-ilai» f h True ↔ test «rabbi-yehudah-b-ilai» f h False) ↔ (test «rabbi-meir» f h True ∨ ¬h) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ShemaMiddleResponse
