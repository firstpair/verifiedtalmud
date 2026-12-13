import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 78b:3-6. Rav Yosef asks Rabbah whether a tree used for ascent constitutes an opening.
MODEL: Compare the two possibilities raised, requiring full usable access or merely structural passage. Twilight access t alone suffices for the comparison with food. Neither solution is attributed to one of the interlocutors.
-/
namespace Talmud.TreeAccessOpening
open Catalog

def test (v w : Person) (p s t d : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbah-b-nachmani» ∧ (s ∧ (p ∨ (t ∧ d)))

theorem criterion (s t d : Prop) :
    test «rav-yosef-b-chiyya» «rabbah-b-nachmani» True s t d ∧ ¬test «rav-yosef-b-chiyya» «rabbah-b-nachmani» False s t d ↔ s ∧ (¬t ∨ ¬d) := by
  simp [test,«rav-yosef-b-chiyya»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (p s d : Prop) (h : test «rav-yosef-b-chiyya» «rabbah-b-nachmani» p s True d) (k : ¬test «rav-yosef-b-chiyya» «rabbah-b-nachmani» p s False d) :
    ¬p ∧ d := by
  simp [test,«rav-yosef-b-chiyya»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.TreeAccessOpening
