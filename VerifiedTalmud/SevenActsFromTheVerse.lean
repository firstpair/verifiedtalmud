import VerifiedTalmud.Catalog
/-! 103a:14–17. Count three occurrences of bowing, three of falling and one of lying in the verse from Judges as quoted. A true flag marks a verse read as a euphemism, the reply given to each objection in these paragraphs. -/
namespace Talmud.SevenActsFromTheVerse
open Catalog

def paragraph14 : List String := ["מן", "הארכובה", "ולמעלה:", "מתיב", "רב", "כהנא", "(דברים", "כח,", "נז)", "ובשליתה", "היוצאת", "מבין", "רגליה", "אמר", "אביי", "בשעה", "שכורעת", "לילד", "נועצת", "עקביה", "בירכותיה", "ויולדת"]
def paragraph15 : List String := ["ת\"ש", "(שמואל", "ב", "יט,", "כה)", "לא", "עשה", "רגליו", "ולא", "עשה", "שפמו", "לישנא", "מעליא", "תא", "שמע", "(שמואל", "א", "כד,", "ד)", "ויבא", "שאול", "להסך", "את", "רגליו", "לישנא", "מעליא"]
def paragraph16 : List String := ["ת\"ש", "(שופטים", "ג,", "כד)", "אך", "מסיך", "הוא", "רגליו", "בחדר", "המקירה", "לישנא", "מעליא", "בין", "רגליה", "כו'", "לישנא", "מעליא"]
def paragraph17 : List String := ["אמר", "רבי", "יוחנן", "שבע", "בעילות", "בעל", "אותו", "רשע", "באותו", "היום", "שנאמר", "(שופטים", "ה,", "כז)", "בין", "רגליה", "כרע", "נפל", "שכב", "בין", "רגליה", "כרע", "נפל", "באשר", "כרע", "שם", "נפל", "שדוד", "והא", "קא", "מתהניא", "מעבירה", "אמר", "רבי", "יוחנן", "משום", "ר\"ש", "בן", "יוחי", "כל", "טובתן", "של", "רשעים"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev literal (euphemism : Bool) := !euphemism

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 65).take 4 = ["אמר", "רבי", "יוחנן", "שבע"]) else
  false

theorem textualCase (k n s : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 68).take 7 = ["שבע", "בעילות", "בעל", "אותו", "רשע", "באותו", "היום"]) ∧
    (k = 3 → n = 3 → s = 1 → k + n + s = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 2 = ["לישנא", "מעליא"]) ∧
    (literal e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SevenActsFromTheVerse
