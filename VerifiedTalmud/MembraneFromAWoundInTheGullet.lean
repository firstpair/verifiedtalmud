import VerifiedTalmud.Catalog
/-! 43a:13. The flag marks a membrane that grew on account of a wound. Rabba says such a membrane in the gullet is not a membrane. The flag marks inspection from the inside. Rabba says the gullet is inspected only from the inside, not from the outside. -/
namespace Talmud.MembraneFromAWoundInTheGullet
open Catalog

def words : List String := ["ואמר", "רבה", "קרום", "שעלה", "מחמת", "מכה", "בוושט", "אינו", "קרום", "ואמר", "רבה", "וושט", "אין", "לו", "בדיקה", "מבחוץ", "אלא", "בפנים", "למאי", "נפקא", "מינה"]

abbrev protects (fromWound : Bool) : Bool := !fromWound
abbrev inspect (inside : Bool) : Bool := inside

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 7 = ["קרום", "שעלה", "מחמת", "מכה", "בוושט", "אינו", "קרום"]) ∧
    (protects true = false ∧ protects false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 7 = ["וושט", "אין", "לו", "בדיקה", "מבחוץ", "אלא", "בפנים"]) ∧
    (inspect true = true ∧ inspect false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MembraneFromAWoundInTheGullet
