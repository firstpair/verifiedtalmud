import VerifiedTalmud.Catalog
/-! 58a:3–5. Abraham answers through Eliezer that the inclination does not exist in that world. The inner measure equals the outer one, which he had measured. -/
namespace Talmud.BanaaMarksTheCaves
open Catalog

def paragraph3 : List String := ["ר'", "בנאה", "הוה", "קא", "מציין", "מערתא", "כי", "מטא", "למערתא", "דאברהם", "אשכחיה", "לאליעזר", "עבד", "אברהם", "דקאי", "קמי", "בבא", "א\"ל", "מאי", "קא", "עביד", "אברהם", "א\"ל", "גאני", "בכנפה", "דשרה", "וקא", "מעיינא", "ליה", "ברישיה"]
def paragraph4 : List String := ["א\"ל", "זיל", "אימא", "ליה", "בנאה", "קאי", "אבבא", "א\"ל", "ליעול", "מידע", "ידיע", "דיצר", "בהאי", "עלמא", "ליכא", "עייל", "עיין", "ונפק"]
def paragraph5 : List String := ["כי", "מטא", "למערתא", "דאדם", "הראשון", "יצתה", "בת", "קול", "ואמרה", "נסתכלת", "בדמות", "דיוקני", "בדיוקני", "עצמה", "אל", "תסתכל", "הא", "בעינא", "לציוני", "מערתא", "כמדת", "החיצונה", "כך", "מדת", "הפנימית", "ולמ\"ד", "שני", "בתים", "זו", "למעלה", "מזו", "כמדת", "עליונה", "כך", "מדת", "התחתונה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayEnter (inclinationPresent : Bool) := !inclinationPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-bannaah» then decide ((words.drop 1).take 4 = ["בנאה", "הוה", "קא", "מציין"]) else
  if p = «abraham» then decide ((words.drop 9).take 1 = ["דאברהם"]) else
  if p = «eliezer» then decide ((words.drop 11).take 3 = ["לאליעזר", "עבד", "אברהם"]) else
  if p = «sarah» then decide ((words.drop 25).take 1 = ["דשרה"]) else
  if p = «adam» then decide ((words.drop 51).take 2 = ["דאדם", "הראשון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-bannaah» = true ∧
     inPassage «abraham» = true ∧
     inPassage «eliezer» = true ∧
     inPassage «sarah» = true ∧
     inPassage «adam» = true ∧
     (words.drop 41).take 4 = ["דיצר", "בהאי", "עלמא", "ליכא"]) ∧
    (mayEnter i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o i n : Nat) :
    (inPassage «rabbi-bannaah» = true ∧
     inPassage «abraham» = true ∧
     inPassage «eliezer» = true ∧
     inPassage «sarah» = true ∧
     inPassage «adam» = true ∧
     (words.drop 68).take 5 = ["כמדת", "החיצונה", "כך", "מדת", "הפנימית"]) ∧
    (o = n → i = o → i = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BanaaMarksTheCaves
