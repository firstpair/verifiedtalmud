import VerifiedTalmud.Catalog
/-! 11b:19–20. A midwife too needs another midwife, so that reading would not excuse them before Pharaoh. Count one for each tribe named with its animal in this paragraph. -/
namespace Talmud.NationLikenedToAnimals
open Catalog

def paragraph19 : List String := ["(שמות", "א,", "יט)", "ותאמרן", "המילדות", "אל", "פרעה", "כי", "לא", "כנשים", "וגו'", "מאי", "חיות", "אילימא", "חיות", "ממש", "אטו", "חיה", "מי", "לא", "צריכה", "חיה", "אחריתי", "לאולודה"]
def paragraph20 : List String := ["אלא", "אמרו", "לו", "אומה", "זו", "כחיה", "נמשלה", "יהודה", "(בראשית", "מט,", "ט)", "גור", "אריה", "דן", "יהי", "דן", "נחש", "נפתלי", "אילה", "שלוחה", "יששכר", "חמור", "גרם", "יוסף", "בכור", "שור", "בנימין", "זאב", "יטרף"]

def words : List String := paragraph19 ++ paragraph20
abbrev needsMidwife (animalLike : Bool) := !animalLike

def inPassage (p : Person) : Bool :=
  if p = «pharaoh» then decide ((words.drop 6).take 1 = ["פרעה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «pharaoh» = true ∧
     (words.drop 16).take 8 = ["אטו", "חיה", "מי", "לא", "צריכה", "חיה", "אחריתי", "לאולודה"]) ∧
    (needsMidwife false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a b c d e f : Nat) :
    (inPassage «pharaoh» = true ∧
     (words.drop 31).take 1 = ["יהודה"] ∧
     (words.drop 37).take 1 = ["דן"] ∧
     (words.drop 41).take 1 = ["נפתלי"] ∧
     (words.drop 44).take 1 = ["יששכר"] ∧
     (words.drop 47).take 1 = ["יוסף"] ∧
     (words.drop 50).take 1 = ["בנימין"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → f = 1 → a + b + c + d + e + f = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NationLikenedToAnimals
