import VerifiedTalmud.Catalog
/-! 9b:6–7. I cite you an entire unattributed mishna and you answer me with Rabbi Eliezer? The first flag says the source is an unattributed mishna, the second that it is the view of a single tanna. Reish Lakish and Rabbi Yoḥanan are named only in the English, so they are not listed. Rabbi Eliezer validates the handful even when the remainder was burned or lost, so the baraita would not need to speak of broken bread. The first flag says the remainder broke, the second that it was burned or lost; for him either suffices. -/
namespace Talmud.WholeMishnaAgainstRabbiEliezer
open Catalog

def paragraph6 : List String := ["א\"ל", "הא", "מני", "רבי", "אליעזר", "היא", "א\"ל", "אנא", "אמינא", "לך", "משנה", "שלימה", "ואמרת", "לי", "את", "רבי", "אליעזר"]
def paragraph7 : List String := ["אי", "ר'", "אליעזר", "מאי", "איריא", "נפרס", "אפי'", "שרוף", "ואבוד", "נמי", "מכשר", "אישתיק"]

def words : List String := paragraph6 ++ paragraph7
abbrev settlesHalakha (unattributedMishna singleTanna : Bool) : Bool := unattributedMishna && !singleTanna
abbrev eliezerValidates (broken burnedOrLost : Bool) : Bool := broken || burnedOrLost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["מני", "רבי", "אליעזר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 10 = ["אנא", "אמינא", "לך", "משנה", "שלימה", "ואמרת", "לי", "את", "רבי", "אליעזר"]) ∧
    (settlesHalakha true false = true ∧ settlesHalakha u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 5 = ["אפי'", "שרוף", "ואבוד", "נמי", "מכשר"]) ∧
    (eliezerValidates false true = true ∧ eliezerValidates true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WholeMishnaAgainstRabbiEliezer
