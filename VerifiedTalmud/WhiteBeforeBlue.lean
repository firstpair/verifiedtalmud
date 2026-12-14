import VerifiedTalmud.Catalog
/-! 38b:5. The flags record white and blue threads. Since neither prevents the other, either one counts in this model. Shmuel’s answer to Levi concerns order on a linen garment. Use positions in a sequence. -/
namespace Talmud.WhiteBeforeBlue
open Catalog

def words : List String := ["איתמר", "נמי", "אמר", "ליה", "לוי", "לשמואל", "אריוך", "לא", "תיתיב", "אכרעך", "עד", "דמפרשת", "לי", "להא", "מילתא", "התכלת", "אינה", "מעכבת", "את", "הלבן", "והלבן", "אינו", "מעכב", "את", "התכלת", "מאי", "היא", "אמר", "ליה", "לא", "נצרכא", "אלא", "לסדין", "בציצית", "דמצוה", "לאקדומי", "לבן", "ברישא"]

abbrev fringed (white blue : Bool) := white || blue

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 4).take 1 = ["לוי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["לשמואל"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 10 = ["התכלת", "אינה", "מעכבת", "את", "הלבן", "והלבן", "אינו", "מעכב", "את", "התכלת"]) ∧
    (fringed w b = false ↔ w = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (w b : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 4 = ["דמצוה", "לאקדומי", "לבן", "ברישא"]) ∧
    (w < b → ¬ b ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhiteBeforeBlue
