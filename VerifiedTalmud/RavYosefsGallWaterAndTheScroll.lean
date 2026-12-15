import VerifiedTalmud.Catalog
/-! 20a:1–3. Test the existing verses with both possibilities for intent. The names and towns are absent. In Rav Yosef’s separate concern about added writing, layered gall water fails permanence. Model only these three objections. -/
namespace Talmud.RavYosefsGallWaterAndTheScroll
open Catalog

def paragraph1 : List String := ["אי", "משום", "כריתות", "דאית", "בה", "הא", "בעינא", "(דברים", "כד,", "א)", "וכתב", "לה", "לשמה", "וליכא"]
def paragraph2 : List String := ["וכי", "תימא", "ליחוש", "דילמא", "אקדים", "ויהב", "ליה", "זוזא", "לספרא", "מעיקרא", "הא", "בעינן", "שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "וליכא"]
def paragraph3 : List String := ["ורב", "יוסף", "מאי", "קמ\"ל", "שאין", "מי", "מילין", "על", "גבי", "מי", "מילין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev teacher := «rav-yosef-b-chiyya»
abbrev passes (intent names permanent : Bool) := intent && names && permanent

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 34).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 4 = ["וכתב", "לה", "לשמה", "וליכא"] ∧
     (words.drop 17).take 7 = ["דילמא", "אקדים", "ויהב", "ליה", "זוזא", "לספרא", "מעיקרא"] ∧
     (words.drop 27).take 7 = ["שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "וליכא"]) ∧
    (passes i false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 34).take 11 = ["ורב", "יוסף", "מאי", "קמ\"ל", "שאין", "מי", "מילין", "על", "גבי", "מי", "מילין"]) ∧
    (teacher = «rav-yosef-b-chiyya» ∧ (passes i n true ≠ passes i n false ↔ i = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

end Talmud.RavYosefsGallWaterAndTheScroll
