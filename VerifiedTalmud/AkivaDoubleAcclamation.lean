import VerifiedTalmud.Catalog
/-! 61b:9–10. Normalize punctuation in the repeated address to Rabbi Akiva. The promise of life in the world to come belongs to the second acclamation. -/
namespace Talmud.AkivaDoubleAcclamation
open Catalog

def paragraph9 : List String := ["בשעה", "שהוציאו", "את", "ר'", "עקיבא", "להריגה", "זמן", "ק\"ש", "היה", "והיו", "סורקים", "את", "בשרו", "במסרקות", "של", "ברזל", "והיה", "מקבל", "עליו", "עול", "מלכות", "שמים", "אמרו", "לו", "תלמידיו", "רבינו", "עד", "כאן", "אמר", "להם", "כל", "ימי", "הייתי", "מצטער", "על", "פסוק", "זה", "בכל", "נפשך", "אפילו", "נוטל", "את", "נשמתך", "אמרתי", "מתי", "יבא", "לידי", "ואקיימנו", "ועכשיו", "שבא", "לידי", "לא", "אקיימנו", "היה", "מאריך", "באחד", "עד", "שיצתה", "נשמתו", "באחד", "יצתה", "ב\"ק", "ואמרה", "אשריך", "ר\"ע", "שיצאה", "נשמתך", "באחד"]
def paragraph10 : List String := ["אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "זו", "תורה", "וזו", "שכרה", "(תהלים", "יז,", "יד)", "ממתים", "ידך", "י\"י", "ממתים", "וגו'", "אמר", "להם", "חלקם", "בחיים", "יצתה", "בת", "קול", "ואמרה", "אשריך", "ר\"ע", "שאתה", "מזומן", "לחיי", "העוה\"ב:"]

def words : List String := paragraph9 ++ paragraph10
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 63).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 60).take 5 = ["יצתה", "ב\"ק", "ואמרה", "אשריך", "ר\"ע"] ∧
     (words.drop 89).take 6 = ["יצתה", "בת", "קול", "ואמרה", "אשריך", "ר\"ע"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 73).take 4 = ["זו", "תורה", "וזו", "שכרה"] ∧
     (words.drop 95).take 4 = ["שאתה", "מזומן", "לחיי", "העוה\"ב:"]) ∧
    (hits.headD 0 < 73 ∧ 73 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 95) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaDoubleAcclamation
