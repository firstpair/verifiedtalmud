import VerifiedTalmud.Catalog
import VerifiedTalmud.DaughterOfTheRapeVictim
/-! 87b:1. The case completes 87a:16. The next two paragraphs separately repeat the words henna and zimma. Read the first analogy in 87b:2 as establishing the family prohibition and the second in 87b:3 as supplying a further consequence conditional on the first. -/
namespace Talmud.TwoStepsInTheDaughterInference
open Catalog

def words : List String := ["דין", "בתו", "מאנוסתו"]

abbrev first1715 := Talmud.DaughterOfTheRapeVictim.paragraph2
abbrev second1715 := Talmud.DaughterOfTheRapeVictim.paragraph3
abbrev stages1715 (henna zimma : Bool) := (henna, henna && zimma)

theorem textualCase  :
    ((words.drop 0).take 3 = ["דין", "בתו", "מאנוסתו"]) ∧
    (first1715.drop 8 = ["הנה","הנה"] ∧ second1715.drop 1 = ["זימה","זימה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h z : Bool) :
    ((words.drop 0).take 3 = ["דין", "בתו", "מאנוסתו"]) ∧
    (stages1715 h z = (true,false) ↔ h = true ∧ z = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases z <;> decide

end Talmud.TwoStepsInTheDaughterInference
