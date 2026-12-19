import VerifiedTalmud.Catalog
/-! 3a:1–3. Compare the suggested restriction to atonement offerings with the rabbinic extension to other consecrated animals that died. The second coordinate records misuse. Model specifically the animal that had no prior designation to die. Take the sin offerings already set apart to die as avoided while alive. The response distinguishes them from an animal that simply died. In both branches the first coordinate, permission to benefit, stays false. -/
namespace Talmud.TheLesserConsecrationsAfterDeath
open Catalog

def paragraph1 : List String := ["אמינא", "חטאת", "הואיל", "ולכפרה", "קא", "אתיא", "לא", "בדילין", "מינה", "אבל", "קדשים", "הואיל", "ולאו", "לכפרה", "קאתי", "בדילי", "מנהון", "ולית", "בהו", "מעילה", "קמ\"ל"]
def paragraph2 : List String := ["וחטאת", "שמתה", "מי", "אית", "בה", "מעילה", "והתנן", "חטאות", "המתות", "ומעות", "ההולכות", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין"]
def paragraph3 : List String := ["אמרי", "חטאות", "המתות", "בחייהן", "בדילין", "מנהון", "לאפוקי", "היכא", "דמחיים", "דלא", "בדילין", "מיניה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context2bp9 : List String := ["אבל", "קדשים", "שמתו", "הואיל", "ובדילין", "מנהון", "אימא", "אפילו", "מעילה", "מדרבנן", "לא", "קמ\"ל"]
def context2bp10 : List String := ["מתו", "נמי", "תנינא", "הנהנה", "מן", "החטאת", "כשהיא", "חיה", "לא", "מעל", "עד", "שיפגום", "וכשהיא", "מתה", "כיון", "דנהנה", "כל", "שהוא", "מעל"]
def candidate (atonement shunnedAlive : Bool) := atonement && !shunnedAlive
def ruling (shunnedAlive : Bool) := (false, !shunnedAlive)

theorem textualCase (a : Bool) :
    ((words.drop 1).take 5 = ["חטאת", "הואיל", "ולכפרה", "קא", "אתיא"] ∧
     (words.drop 9).take 6 = ["אבל", "קדשים", "הואיל", "ולאו", "לכפרה", "קאתי"] ∧
     (words.drop 20).take 1 = ["קמ\"ל"]) ∧
    (((context2bp9.drop 0).take 3 = ["אבל", "קדשים", "שמתו"] ∧ (context2bp10.drop 12).take 7 = ["וכשהיא", "מתה", "כיון", "דנהנה", "כל", "שהוא", "מעל"]) ∧ (candidate a false ≠ (ruling false).2 ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 21).take 6 = ["וחטאת", "שמתה", "מי", "אית", "בה", "מעילה"] ∧
     (words.drop 34).take 4 = ["לא", "נהנין", "ולא", "מועלין"] ∧
     (words.drop 41).take 3 = ["בחייהן", "בדילין", "מנהון"]) ∧
    ((ruling s).1 = false ∧ ((ruling s).2 = false ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheLesserConsecrationsAfterDeath
