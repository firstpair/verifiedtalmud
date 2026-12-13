import VerifiedTalmud.Catalog
/-! 110b:8. Compare the timing of deafness in the two cases that Rav Yosef proposes as a possible answer. -/
namespace Talmud.TwoHearingHistories
open Catalog

def words : List String := ["כי", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "מ\"ט", "תותביה", "מהא", "דיכול", "לשנויי", "לך", "אחיות", "חרשות", "מעיקרא", "נכריות", "פקחות", "ואח\"כ", "נתחרשו"]

def named (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["דרב", "יוסף"]) else
  false
def comparable (fromStartA fromStartB : Bool) := fromStartA == fromStartB

theorem histories :
    named «rav-yosef-b-chiyya» = true ∧
    (words.drop 12).take 3 = ["אחיות", "חרשות", "מעיקרא"] ∧
    (words.drop 15).take 4 = ["נכריות", "פקחות", "ואח\"כ", "נתחרשו"] ∧
    (comparable true false = false) := by
  decide

theorem condition (a b : Bool) :
    named «rav-yosef-b-chiyya» = true ∧
    (words.drop 9).take 3 = ["דיכול", "לשנויי", "לך"] ∧
    (comparable a b = true ↔ a = b) := by
  cases a <;> cases b <;> decide

end Talmud.TwoHearingHistories
