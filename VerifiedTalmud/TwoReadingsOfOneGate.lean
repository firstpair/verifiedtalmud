import VerifiedTalmud.Catalog
/-! 91a:12–14. Treat restriction on local altars as the first conclusion. The other would exclude an individual offering. Use the aligned inference from man to the eligibility of one participant. Preserve the separate altar interpretation. -/
namespace Talmud.TwoReadingsOfOneGate
open Catalog

def paragraph12 : List String := ["ת\"ל", "לא", "תוכל", "לזבוח", "את", "הפסח", "באחד", "שעריך", "יכול", "אף", "בשעת", "היתר", "הבמות", "כן", "ת\"ל", "באחד", "שעריך", "לא", "אמרו", "אלא", "בשעה", "שכל", "ישראל", "נכנסין", "בשער", "אחד"]
def paragraph13 : List String := ["ור\"י", "האי", "מנא", "ליה", "תרתי", "שמעת", "מינה"]
def paragraph14 : List String := ["ולר'", "יוסי", "ממאי", "דלהכי", "דקאמר", "ר\"ש", "דילמא", "כדקאמר", "ר'", "יהודה", "הוא", "דאתא", "אמר", "לך", "לא", "סלקא", "דעתך", "דהא", "כתיב", "(שמות", "יב,", "ד)", "איש", "לפי", "אכלו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev compatible (allowsOne excludesOne : Bool) := ¬ (allowsOne = true ∧ excludesOne = true)
abbrev readings (individual altar : Bool) := individual.toNat + altar.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 33).take 2 = ["ולר'", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 38).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 2 = ["באחד", "שעריך"] ∧
     (words.drop 30).take 3 = ["תרתי", "שמעת", "מינה"]) ∧
    (readings i true = 2 ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 4 = ["ממאי", "דלהכי", "דקאמר", "ר\"ש"] ∧
     (words.drop 55).take 3 = ["איש", "לפי", "אכלו"]) ∧
    (compatible true i ↔ readings i true = 1) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoReadingsOfOneGate
