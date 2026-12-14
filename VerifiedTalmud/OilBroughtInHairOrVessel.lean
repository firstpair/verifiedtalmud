import VerifiedTalmud.Catalog
/-! 128b:21–22. The first flag says wringing applies to hair, the second that the oil comes in a vessel. If wringing applies and the oil is in the hair itself, it would be forbidden. Rabba and Rav Yosef deny wringing in hair; Rav Ashi grants it but has the oil carried in a vessel by way of the hair. Either answer removes the prohibition. -/
namespace Talmud.OilBroughtInHairOrVessel
open Catalog

def paragraph21 : List String := ["אם", "היתה", "צריכה", "לשמן", "וכו':", "תיפוק", "ליה", "משום", "סחיטה"]
def paragraph22 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרווייהו", "אין", "סחיטה", "בשיער", "רב", "אשי", "אמר", "אפי'", "תימא", "יש", "סחיטה", "בשיער", "מביאה", "לה", "בכלי", "דרך", "שערה", "דכמה", "דאפשר", "לשנויי", "משנינן"]

def words : List String := paragraph21 ++ paragraph22
abbrev forbiddenCarry (wringingInHair inVessel : Bool) : Bool := wringingInHair && !inVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["ורב", "יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 4 = ["תיפוק", "ליה", "משום", "סחיטה"]) ∧
    (forbiddenCarry true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 5 = ["מביאה", "לה", "בכלי", "דרך", "שערה"]) ∧
    (forbiddenCarry a b = false ↔ (a = false ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OilBroughtInHairOrVessel
