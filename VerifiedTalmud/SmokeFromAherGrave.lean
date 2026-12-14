import VerifiedTalmud.Catalog
/-! 15b:3–4. The flags record the deaths of Rabbi Meir and Rabbi Yoḥanan in narrative order. The model follows the two reports and nothing else. The story says the smoke then ceased. -/
namespace Talmud.SmokeFromAherGrave
open Catalog

def paragraph3 : List String := ["כי", "נח", "נפשיה", "דאחר", "אמרי", "לא", "מידן", "לידייניה", "ולא", "לעלמא", "דאתי", "ליתי", "לא", "מידן", "לידייניה", "משום", "דעסק", "באורייתא", "ולא", "לעלמא", "דאתי", "ליתי", "משום", "דחטא", "אמר", "ר\"מ", "מוטב", "דלידייניה", "וליתי", "לעלמא", "דאתי", "מתי", "אמות", "ואעלה", "עשן", "מקברו", "כי", "נח", "נפשיה", "דר'", "מאיר", "סליק", "קוטרא", "מקבריה", "דאחר"]
def paragraph4 : List String := ["אמר", "ר'", "יוחנן", "גבורתא", "למיקלא", "רביה", "חד", "הוה", "ביננא", "ולא", "מצינן", "לאצוליה", "אי", "נקטיה", "ביד", "מאן", "מרמי", "ליה", "מאן", "אמר", "מתי", "אמות", "ואכבה", "עשן", "מקברו", "כי", "נח", "נפשיה", "דר'", "יוחנן", "פסק", "קוטרא", "מקבריה", "דאחר", "פתח", "עליה", "ההוא", "ספדנא", "אפילו", "שומר", "הפתח", "לא", "עמד", "לפניך", "רבינו"]

def words : List String := paragraph3 ++ paragraph4
abbrev smoke (meirDied yohananDied : Bool) := meirDied && !yohananDied

def inPassage (p : Person) : Bool :=
  if p = «elisha-ben-abuya» then decide ((words.drop 3).take 1 = ["דאחר"]) else
  if p = «rabbi-meir» then decide ((words.drop 40).take 1 = ["מאיר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «elisha-ben-abuya» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 5 = ["מתי", "אמות", "ואעלה", "עשן", "מקברו"]) ∧
    (smoke m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «elisha-ben-abuya» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 5 = ["מתי", "אמות", "ואכבה", "עשן", "מקברו"]) ∧
    (smoke m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SmokeFromAherGrave
