import VerifiedTalmud.Catalog
/-! 85a:7–8. One uses the area by throwing and lowering, the other only by lowering; counted as ways of use. The first flag marks the ruin adjacent to his house, the second use by throwing; of the three ruins each may use only his adjacent one. -/
namespace Talmud.TwoHousesAndThreeRuins
open Catalog

def paragraph7 : List String := ["דלמא", "שאני", "הכא", "דכיון", "דלזה", "בזריקה", "ושלשול", "ולזה", "בשלשול", "לחודיה", "כלזה", "בזריקה", "ולזה", "בפתח", "דמי"]
def paragraph8 : List String := ["אלא", "מהא", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "שני", "בתים", "ושלש", "חורבות", "ביניהם", "זה", "משתמש", "בסמוך", "שלו", "על", "ידי", "זריקה", "וזה", "משתמש", "בסמוך", "שלו", "על", "ידי", "זריקה"]

def words : List String := paragraph7 ++ paragraph8
abbrev convenience (throwing lowering : Bool) : Nat := (if throwing then 1 else 0) + (if lowering then 1 else 0)
abbrev ruins : Nat := 3
abbrev usable (adjacent byThrowing : Bool) := adjacent && byThrowing

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 3 = ["דאמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 24).take 3 = ["אמר", "רב", "שני"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["בזריקה", "ושלשול", "ולזה", "בשלשול", "לחודיה"]) ∧
    (convenience true true = 2 ∧ convenience false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 7 = ["זה", "משתמש", "בסמוך", "שלו", "על", "ידי", "זריקה"]) ∧
    (usable true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoHousesAndThreeRuins
