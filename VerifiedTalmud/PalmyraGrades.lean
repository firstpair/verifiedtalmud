import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:6:6-7. Naḥman bar Jacob accepts converts from Palmyra and Yoḥanan affirms their standing. The parallel distinguishes full approval from admission.
MODEL: Treat admission as a necessary consequence of full approval. Test compatibility with the stated minimum, without assigning the unidentified pair.
-/
namespace Talmud.PalmyraGrades
open Catalog

def test (v : Person) (admitted approve : Prop) := (approve → admitted) ∧ (v=«rav-nachman-b-yaakov» ∧ admitted ∨ v=«rabbi-yochanan-b-napacha» ∧ approve)

theorem criterion (a p : Prop) :
    test «rabbi-yochanan-b-napacha» a p → test «rav-nachman-b-yaakov» a p := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a p : Prop) :
    test «rav-nachman-b-yaakov» a p ∧ ¬test «rabbi-yochanan-b-napacha» a p ↔ a ∧ ¬p := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PalmyraGrades
