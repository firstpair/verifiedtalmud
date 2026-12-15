import VerifiedTalmud.Catalog
/-! 105a:8–10. Separate the capacity to form a heap from yield sufficient for sowing under Rabbi Yehuda. For a shovel standing without support vary whether its edges must also fit inside the heap. Leave the question open here. -/
namespace Talmud.TheSharecropperAndTheStandingShovel
open Catalog

def paragraph8 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "ולא", "עשתה", "אם", "יש", "בה", "כדי", "להעמיד", "כרי", "חייב", "לטפל", "בה", "א\"ר", "יהודה", "מאי", "קצבה", "בכרי", "אלא", "אם", "יש", "בה", "כדי", "נפילה:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "המקבל", "שדה", "מחבירו", "ולא", "עשתה", "אם", "יש", "בה", "כדי", "להעמיד", "כרי", "חייב", "לטפל", "בה", "שכך", "כותב", "לו", "אנא", "אוקים", "ואניר", "ואזרע", "ואחצוד", "ואעמר", "ואדוש", "ואידרי", "ואוקים", "כריא", "קדמך", "ותיתי", "אנת", "ותיטול", "פלגא", "ואנא", "בעמלי", "ובנפקות", "ידי", "פלגא"]
def paragraph10 : List String := ["וכמה", "כדי", "להעמיד", "בה", "כרי", "א\"ר", "יוסי", "בר'", "חנינא", "כדי", "שתעמוד", "בו", "הרחת", "איבעיא", "להו", "רחת", "היוצא", "מהאי", "גיסא", "להאי", "גיסא", "מאי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mustWork (yehuda heap seed : Bool) := if yehuda then seed else heap
abbrev shovelTest (stands protrudes strict : Bool) := stands && !(protrudes && strict)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 71).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 6).take 9 = ["אם", "יש", "בה", "כדי", "להעמיד", "כרי", "חייב", "לטפל", "בה"] ∧
     (words.drop 17).take 9 = ["מאי", "קצבה", "בכרי", "אלא", "אם", "יש", "בה", "כדי", "נפילה:"]) ∧
    ((mustWork true h s ≠ mustWork false h s) ↔ h ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 74).take 4 = ["כדי", "שתעמוד", "בו", "הרחת"] ∧
     (words.drop 80).take 7 = ["רחת", "היוצא", "מהאי", "גיסא", "להאי", "גיסא", "מאי"]) ∧
    ((shovelTest true p true ≠ shovelTest true p false) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheSharecropperAndTheStandingShovel
