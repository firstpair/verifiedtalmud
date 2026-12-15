import VerifiedTalmud.Catalog
/-! 2b:15–17. The number is the distance in cubits. Above, below or opposite, the wall must be four cubits away, so that he cannot peer in or darken the window. Rav Naḥman (bar Yaakov) in the name of Shmuel: four cubits. The number is the height, the flag says the roof adjoins the other’s courtyard. -/
namespace Talmud.WindowsAndTheRoofParapet
open Catalog

def paragraph15 : List String := ["תא", "שמע", "החלונות", "בין", "מלמעלה", "בין", "מלמטה", "ובין", "מכנגדן", "ד'", "אמות", "ותני", "עלה", "מלמעלן", "כדי", "שלא", "יציץ", "ויראה", "מלמטן", "כדי", "שלא", "יעמוד", "ויראה", "מכנגדן", "כדי", "שלא", "יאפיל"]
def paragraph16 : List String := ["הזיקא", "דבית", "שאני"]
def paragraph17 : List String := ["תא", "שמע", "דאמר", "רב", "נחמן", "אמר", "שמואל", "גג", "הסמוך", "לחצר", "חבירו", "עושין", "לו", "מעקה", "גבוה", "ד'", "אמות", "שאני", "התם", "דאמר", "ליה", "בעל", "החצר", "לבעל", "הגג", "לדידי", "קביעה", "לי", "תשמישי", "לדידך", "לא", "קביעה", "לך", "תשמישתך", "ולא", "ידענא", "בהי", "עידנא", "סליקא", "ואתית"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev farEnough (cubits : Nat) : Bool := decide (cubits ≥ 4)
abbrev parapetOk (heightCubits : Nat) (roofBesideCourtyard : Bool) : Bool := !roofBesideCourtyard || decide (heightCubits ≥ 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 5 = ["דאמר", "רב", "נחמן", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 3 = ["אמר", "שמואל", "גג"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 9 = ["החלונות", "בין", "מלמעלה", "בין", "מלמטה", "ובין", "מכנגדן", "ד'", "אמות"]) ∧
    (farEnough 4 = true ∧ farEnough 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 37).take 8 = ["גג", "הסמוך", "לחצר", "חבירו", "עושין", "לו", "מעקה", "גבוה"]) ∧
    (parapetOk 4 true = true ∧ parapetOk 3 true = false ∧ parapetOk h false = true) := by
  refine ⟨by decide, ?_⟩
  simp [parapetOk]

end Talmud.WindowsAndTheRoofParapet
