import VerifiedTalmud.Catalog
/-! 5a:7. What was forbidden by an explicit count needs an explicit release; the wives forbidden before Sinai were permitted only by “return to your tents”. The flags mark the counted prohibition and the explicit release. Rav Yosef; anyone the model marks as deriving this is he. -/
namespace Talmud.RavYosefOnReturnToYourTents
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דכתיב", "(דברים", "ה,", "ל)", "לך", "אמור", "להם", "שובו", "לכם", "לאהליכם", "ואומר", "(שמות", "יט,", "יג)", "במשוך", "היובל", "המה", "יעלו", "בהר"]

abbrev permitted (forbiddenByCount explicitRelease : Bool) : Bool := !forbiddenByCount || explicitRelease
abbrev derived (p : Person) : Bool := decide (p = «rav-yosef-b-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 6 = ["לך", "אמור", "להם", "שובו", "לכם", "לאהליכם"]) ∧
    (permitted true false = false ∧ permitted true true = true ∧ permitted false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה"]) ∧
    (∀ p : Person, derived p = true → p = «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavYosefOnReturnToYourTents
