import VerifiedTalmud.Catalog
/-! 9a:3–4. Compare divine notice in the first reading with public disclosure in the second. Use the two textual markers for the audiences. Fix divine notice and vary public exposure in the two explanations. -/
namespace Talmud.TheTwoReadingsOfSecrecy
open Catalog

def paragraph3 : List String := ["היא", "עשתה", "בסתר", "(תהלים", "צא,", "א)", "יושב", "בסתר", "עליון", "שם", "בה", "פנים", "שנאמר", "(איוב", "כד,", "טו)", "ועין", "נואף", "שמרה", "נשף", "לאמר", "לא", "תשורני", "עין", "וגו'"]
def paragraph4 : List String := ["דבר", "אחר", "היא", "עשתה", "בסתר", "המקום", "פירסמה", "בגלוי", "שנאמר", "(משלי", "כו,", "כו)", "תכסה", "שנאה", "במשאון", "תגלה", "רעתו", "בקהל", "(וגו')"]

def words : List String := paragraph3 ++ paragraph4
abbrev audience (second : Bool) := if second then "בקהל" else "עליון"
abbrev hiddenFromAll (noticed publicized : Bool) := !noticed && !publicized

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 13).take 1 = ["(איוב"]) else
  false

theorem textualCase  :
    (inPassage «book-of-job» = true ∧
     (words.drop 6).take 3 = ["יושב", "בסתר", "עליון"] ∧
     (words.drop 20).take 4 = ["לאמר", "לא", "תשורני", "עין"] ∧
     (words.drop 40).take 3 = ["תגלה", "רעתו", "בקהל"]) ∧
    (audience false ≠ audience true ∧ audience true = "בקהל") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «book-of-job» = true ∧
     (words.drop 9).take 3 = ["שם", "בה", "פנים"] ∧
     (words.drop 30).take 3 = ["המקום", "פירסמה", "בגלוי"]) ∧
    (hiddenFromAll true p = false ∧ hiddenFromAll false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoReadingsOfSecrecy
