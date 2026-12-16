import VerifiedTalmud.Catalog
/-! 17a:1. The comparison tracks the handful and the frankincense separately. Intention during the first act directed to eating the remainder leaves the incense outside its scope. In the cited case the first act supplies the occasion and the intended later burning supplies the other component. Both are needed in this argument. -/
namespace Talmud.IntentionDirectedToTheOtherPermittingAct
open Catalog

def words : List String := ["חריפי", "דפומבדיתא", "הקטרה", "מפגלת", "הקטרה", "ואפילו", "לרבנן", "דאמרי", "אין", "מפגלין", "בחצי", "מתיר", "ה\"מ", "היכא", "דחישב", "ביה", "בשירים", "ולבונה", "במילתא", "קיימא", "אבל", "הכא", "דחישב", "לה", "בלבונה", "כמה", "דחישב", "ביה", "בכוליה", "מתיר", "דמי"]

abbrev covers178 (duringHandful aimedAtIncense : Bool) := (duringHandful, duringHandful && aimedAtIncense)

theorem textualCase (h : Bool) :
    ((words.drop 8).take 4 = ["אין", "מפגלין", "בחצי", "מתיר"] ∧
     (words.drop 14).take 6 = ["דחישב", "ביה", "בשירים", "ולבונה", "במילתא", "קיימא"]) ∧
    (covers178 h false = (h,false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h i : Bool) :
    ((words.drop 20).take 11 = ["אבל", "הכא", "דחישב", "לה", "בלבונה", "כמה", "דחישב", "ביה", "בכוליה", "מתיר", "דמי"]) ∧
    (covers178 h i = (true,true) ↔ h = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

end Talmud.IntentionDirectedToTheOtherPermittingAct
