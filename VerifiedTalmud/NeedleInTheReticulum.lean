import VerifiedTalmud.Catalog
/-! 51a:3–4. The flag marks blood found adhering at the puncture. With a needle present, blood would have clung had the wound come first. A needle was found in the thick wall of the reticulum on one side and the animal was declared a tereifa. -/
namespace Talmud.NeedleInTheReticulum
open Catalog

def paragraph3 : List String := ["ומאי", "שנא", "מכל", "נקובי", "דעלמא", "דאע\"ג", "דליכא", "דם", "טריף", "מר", "התם", "ליכא", "מידי", "למיסרך", "הכא", "כיון", "דאיכא", "מחט", "אי", "איתא", "דקודם", "שחיטה", "הוא", "מיסרך", "הוה", "סריך"]
def paragraph4 : List String := ["א\"ל", "רב", "ספרא", "לאביי", "חזי", "מר", "האי", "צורבא", "מרבנן", "דאתא", "ממערבא", "ואמר", "רב", "עוירא", "שמני", "ואמר", "מעשה", "ובא", "לפני", "רבי", "מחט", "שנמצאת", "בעובי", "בית", "הכוסות", "מצד", "אחד", "וטרפה", "שלח", "ליה", "לא", "אתא", "לגביה", "אזל", "הוא", "לגביה", "הוה", "קאי", "אאיגרא", "אמר", "ניחות", "מר", "וניתי", "לא", "נחית", "סליק", "הוא", "לגביה", "א\"ל", "אימא", "לי", "גופא", "דעובדא", "היכי", "הוה"]

def words : List String := paragraph3 ++ paragraph4
abbrev suspectBeforeSlaughter (bloodFound : Bool) := bloodFound
abbrev reportedCase (p : Person) : Option Person := if p = «rav-avira» then some «rabi» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 28).take 1 = ["ספרא"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["לאביי"]) else
  if p = «rav-avira» then decide ((words.drop 39).take 1 = ["עוירא"]) else
  if p = «rabi» then decide ((words.drop 44).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-avira» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 11 = ["כיון", "דאיכא", "מחט", "אי", "איתא", "דקודם", "שחיטה", "הוא", "מיסרך", "הוה", "סריך"]) ∧
    (suspectBeforeSlaughter b = true ↔ b = true ∧ suspectBeforeSlaughter false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-avira» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 37).take 9 = ["ואמר", "רב", "עוירא", "שמני", "ואמר", "מעשה", "ובא", "לפני", "רבי"]) ∧
    (reportedCase «rav-avira» = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleInTheReticulum
