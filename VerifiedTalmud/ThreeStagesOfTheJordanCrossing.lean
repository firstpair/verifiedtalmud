import VerifiedTalmud.Catalog
/-! 95b:7. The ranks encode the narrated decrease in water level across the three groups in Sennacherib’s army. They are ordinal labels rather than measured depths. Only the final group is described as raising dust and needing water from elsewhere. -/
namespace Talmud.ThreeStagesOfTheJordanCrossing
open Catalog

def words : List String := ["תנא", "ראשונים", "עברו", "בשחי", "שנאמר", "(ישעיהו", "ח,", "ח)", "וחלף", "ביהודה", "שטף", "ועבר", "אמצעיים", "עברו", "בקומה", "שנאמר", "(ישעיהו", "ח,", "ח)", "עד", "צואר", "יגיע", "אחרונים", "העלו", "עפר", "ברגליהם", "ולא", "מצאו", "מים", "בנהר", "לשתות", "עד", "שהביאו", "מים", "ממקום", "אחר", "ושתו", "שנאמר", "(ישעיהו", "לז,", "כה)", "אני", "קרתי", "ושתיתי", "מים", "וגו'"]

abbrev stages825 := [("swimming",2),("upright",1),("dust",0)]

def inPassage (p : Person) : Bool :=
  if p = «sennacherib» then decide ((words.drop 41).take 4 = ["אני", "קרתי", "ושתיתי", "מים"]) else
  false

theorem textualCase  :
    (inPassage «sennacherib» = true ∧
     (words.drop 1).take 3 = ["ראשונים", "עברו", "בשחי"] ∧
     (words.drop 12).take 3 = ["אמצעיים", "עברו", "בקומה"] ∧
     (words.drop 22).take 4 = ["אחרונים", "העלו", "עפר", "ברגליהם"]) ∧
    ((stages825.map Prod.snd).Pairwise (· > ·) ∧ stages825.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sennacherib» = true ∧
     (words.drop 26).take 11 = ["ולא", "מצאו", "מים", "בנהר", "לשתות", "עד", "שהביאו", "מים", "ממקום", "אחר", "ושתו"]) ∧
    (stages825.filter (fun x => x.2 == 0) = [("dust",0)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeStagesOfTheJordanCrossing
