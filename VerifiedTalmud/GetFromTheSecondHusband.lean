import VerifiedTalmud.Catalog
/-! 88b:15–16. His marriage was not valid. A decree, lest people think a married woman left without a bill of divorce. -/
namespace Talmud.GetFromTheSecondHusband
open Catalog

def paragraph15 : List String := ["צריכה", "גט", "מזה", "ומזה:", "בשלמא", "מראשון", "תבעי", "גט", "אלא", "משני", "אמאי", "זנות", "בעלמא", "הוא"]
def paragraph16 : List String := ["אמר", "רב", "הונא", "גזירה", "שמא", "יאמרו", "גירש", "זה", "ונשא", "זה", "ונמצאת", "אשת", "איש", "יוצאה", "בלא", "גט", "אי", "הכי", "סיפא", "דקתני", "אמרו", "לה", "מת", "בעלך", "ונתקדשה", "ואח\"כ", "בא", "בעלה", "מותרת", "לחזור", "לו", "התם", "נמי", "נימא", "גירש", "זה", "וקדש", "זה", "ונמצאת", "אשת", "איש", "יוצאה", "שלא", "בגט"]

def words : List String := paragraph15 ++ paragraph16
abbrev needsGet (validMarriage decree : Bool) := validMarriage || decree

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 15).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 6 = ["אלא", "משני", "אמאי", "זנות", "בעלמא", "הוא"]) ∧
    (needsGet false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 17).take 13 = ["גזירה", "שמא", "יאמרו", "גירש", "זה", "ונשא", "זה", "ונמצאת", "אשת", "איש", "יוצאה", "בלא", "גט"]) ∧
    (needsGet v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GetFromTheSecondHusband
