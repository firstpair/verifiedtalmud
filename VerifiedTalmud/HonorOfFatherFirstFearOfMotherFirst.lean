import VerifiedTalmud.Catalog
/-! 31a:1–2. A child honors his mother more, so honor of the father is put first; he fears his father more, so fear of the mother is put first. The flag marks honor. A baraita is taught before Rav Naḥman (plain רב נחמן, taken as Rav Naḥman bar Yaakov); Rabbi Yitzḥak (the Amora, rabbi-yitzhak) says one who sins in secret pushes away the feet of the Divine Presence. The flag marks a secret sin. -/
namespace Talmud.HonorOfFatherFirstFearOfMotherFirst
open Catalog

def paragraph1 : List String := ["שמשדלתו", "בדברים", "לפיכך", "הקדים", "הקב\"ה", "כיבוד", "אב", "לכיבוד", "אם", "וגלוי", "וידוע", "לפני", "מי", "שאמר", "והיה", "העולם", "שהבן", "מתיירא", "מאביו", "יותר", "מאמו", "מפני", "שמלמדו", "תורה", "לפיכך", "הקדים", "הקב\"ה", "מורא", "האם", "למורא", "האב"]
def paragraph2 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "בזמן", "שאדם", "מצער", "את", "אביו", "ואת", "אמו", "אמר", "הקב\"ה", "יפה", "עשיתי", "שלא", "דרתי", "ביניהם", "שאלמלי", "דרתי", "ביניהם", "ציערוני", "אמר", "ר'", "יצחק", "כל", "העובר", "עבירה", "בסתר", "כאילו", "דוחק", "רגלי", "שכינה", "שנאמר", "(ישעיהו", "סו,", "א)", "כה", "אמר", "ה'", "השמים", "כסאי", "והארץ", "הדום", "רגלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstNamed (honor : Bool) : String := if honor then "father" else "mother"
abbrev pushesShekhina (p : Person) (secret : Bool) : Bool := decide (p = «rabbi-yitzhak») && secret

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 2 = ["דרב", "נחמן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 55).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 7 = ["לפיכך", "הקדים", "הקב\"ה", "כיבוד", "אב", "לכיבוד", "אם"]) ∧
    (firstNamed true = "father" ∧ firstNamed false = "mother") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 54).take 11 = ["אמר", "ר'", "יצחק", "כל", "העובר", "עבירה", "בסתר", "כאילו", "דוחק", "רגלי", "שכינה"]) ∧
    (pushesShekhina «rabbi-yitzhak» s = s ∧ pushesShekhina «rav-nachman-b-yaakov» s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HonorOfFatherFirstFearOfMotherFirst
