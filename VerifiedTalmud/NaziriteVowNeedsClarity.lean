import VerifiedTalmud.Catalog
/-! 34a:1–2. This is the view Rabbi Yehuda reports from Rabbi Tarfon. The second flag marks that the fact was known when he vowed. Let c be the amount named and m the amount that could be measured afterwards. -/
namespace Talmud.NaziriteVowNeedsClarity
open Catalog

def paragraph1 : List String := ["אילימא", "ר'", "טרפון", "מי", "הוי", "נזיר", "כיון", "דבשעתא", "דקא", "נזר", "לא", "ידע", "אי", "פלוני", "הוא", "ואי", "לא", "מי", "חלה", "עליה", "נזירות", "והתניא", "ר'", "יהודה", "אומר", "משום", "ר'", "טרפון", "אין", "אחד", "מהן", "נזיר", "לפי", "שלא", "נתנה", "נזירות", "אלא", "להפלאה"]
def paragraph2 : List String := ["אלא", "ר\"י", "דכרי", "הוא", "דתניא", "הריני", "נזיר", "על", "מנת", "שיהא", "בכרי", "הזה", "מאה", "כור", "והלך", "ומצאו", "שנגנב", "או", "שאבד", "ר\"ש", "אוסר", "ור'", "יהודה", "מתיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev nazirite (conditionTrue knownAtVow : Bool) := conditionTrue && knownAtVow
abbrev citedFrom (p : Person) : Option Person := if p = «rabbi-yehudah-b-ilai» then some «rabbi-tarfon» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["יהודה", "אומר", "משום"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 27).take 2 = ["טרפון", "אין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 28).take 10 = ["אין", "אחד", "מהן", "נזיר", "לפי", "שלא", "נתנה", "נזירות", "אלא", "להפלאה"]) ∧
    (nazirite c false = false ∧ citedFrom «rabbi-yehudah-b-ilai» = some «rabbi-tarfon») := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c m : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 45).take 7 = ["על", "מנת", "שיהא", "בכרי", "הזה", "מאה", "כור"]) ∧
    (c = 100 → m = 0 → m < c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NaziriteVowNeedsClarity
