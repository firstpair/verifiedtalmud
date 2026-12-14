import VerifiedTalmud.Catalog
/-! 72a:14–15. The first flag marks that she deceived him by naming a baker who prepared the dough, the second that he knew at the time. For unfulfilled vows children die; Rav Naḥman cites another verse for it. -/
namespace Talmud.ChallaAndUnfulfilledVows
open Catalog

def paragraph14 : List String := ["ולא", "קוצה", "לה", "חלה:", "היכי", "דמי", "אי", "דידע", "נפרוש", "אי", "דלא", "ידע", "מנא", "ידע", "לא", "צריכא", "דאמרה", "ליה", "פלוני", "גבל", "תיקן", "לי", "את", "העיסה", "ואזיל", "שייליה", "ואשתכח", "שיקרא:"]
def paragraph15 : List String := ["ונודרת", "ואינה", "מקיימת:", "דאמר", "מר", "בעון", "נדרים", "בנים", "מתים", "שנאמר", "(קהלת", "ה,", "ה)", "אל", "תתן", "את", "פיך", "לחטיא", "את", "בשרך", "וגו'", "ואיזו", "הן", "מעשה", "ידיו", "של", "אדם", "הוי", "אומר", "בניו", "ובנותיו", "רב", "נחמן", "אמר", "מהכא", "(ירמיהו", "ב,", "ל)", "לשוא", "הכיתי", "את", "בניכם", "לשוא", "על", "עסקי", "שוא"]

def words : List String := paragraph14 ++ paragraph15
abbrev loses (deceived knewAtTime : Bool) := deceived && !knewAtTime
abbrev childrenAtRisk (vowed fulfilled : Bool) := vowed && !fulfilled

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 59).take 4 = ["רב", "נחמן", "אמר", "מהכא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 6 = ["פלוני", "גבל", "תיקן", "לי", "את", "העיסה"]) ∧
    (loses true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 33).take 4 = ["בעון", "נדרים", "בנים", "מתים"]) ∧
    (childrenAtRisk true false = true ∧ childrenAtRisk true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallaAndUnfulfilledVows
