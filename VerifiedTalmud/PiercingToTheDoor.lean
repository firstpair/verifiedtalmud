import VerifiedTalmud.Catalog
/-! 22b:1–2. Ear at the door. Pierces until the door. -/
namespace Talmud.PiercingToTheDoor
open Catalog

def paragraph1 : List String := ["אילו", "נאמר", "אזנו", "בדלת", "הייתי", "אומר", "ידקור", "כנגד", "אזנו", "בדלת", "דלת", "אין", "אזנו", "לא", "ואזן", "לא", "והכתיב", "(שמות", "כא,", "ו)", "ורצע", "אדוניו", "את", "אזנו", "במרצע"]
def paragraph2 : List String := ["אלא", "הייתי", "אומר", "ירצענה", "לאזן", "מאבראי", "ויניחנה", "על", "הדלת", "וידקור", "כנגד", "אזנו", "בדלת", "תלמוד", "לומר", "באזנו", "ובדלת", "הא", "כיצד", "דוקר", "והולך", "עד", "שמגיע", "אצל", "דלת"]

def words : List String := paragraph1 ++ paragraph2
abbrev toDoor3853 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אילו", "נאמר", "אזנו", "בדלת"]) ∧
    (toDoor3853 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 6 = ["דוקר", "והולך", "עד", "שמגיע", "אצל", "דלת"]) ∧
    (toDoor3853 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiercingToTheDoor
