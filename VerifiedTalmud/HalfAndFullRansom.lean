import VerifiedTalmud.Catalog
/-! 48b:5–8. Let the full ransom be twice the half in a common unit. Ulla joins Rabbi Yose the Galilean to Rabbi Tarfon, so the ransom is paid in full. -/
namespace Talmud.HalfAndFullRansom
open Catalog

def paragraph5 : List String := ["היה", "אביו", "או", "בנו", "לתוכו", "משלם", "את", "הכופר:", "ואמאי", "הא", "תם", "הוא", "אמר", "רב", "במועד", "ליפול", "על", "בני", "אדם", "בבורות", "עסקינן"]
def paragraph6 : List String := ["א\"ה", "בר", "קטלא", "הוא", "אמר", "רב", "יוסף", "דחזא", "ירוקא", "ונפל"]
def paragraph7 : List String := ["שמואל", "אמר", "הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "תם", "משלם", "חצי", "כופר"]
def paragraph8 : List String := ["עולא", "אמר", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "כר'", "טרפון", "דאמר", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם", "ה\"נ", "כופר", "שלם", "משלם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "במועד"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 27).take 1 = ["יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 2 = ["שמואל", "אמר"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 36).take 2 = ["יוסי", "הגלילי"]) else
  if p = «ulla» then decide ((words.drop 44).take 1 = ["עולא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 52).take 1 = ["טרפון"]) else
  false

theorem textualCase (full half : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 40).take 4 = ["תם", "משלם", "חצי", "כופר"]) ∧
    (full = 2*half → full - half = half) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (full half : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 57).take 3 = ["נזק", "שלם", "משלם"]) ∧
    (full = 2*half → half ≤ full) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfAndFullRansom
