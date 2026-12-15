import VerifiedTalmud.Catalog
/-! 113b:12. The first flag marks boiling water, the second a miracle. With boiling water the pitched ark could move only by a miracle. The first flag marks being inside the ark, the second that the water was cooled at its sides. A miracle cooled the water at the sides of the ark, so Og, outside it, survived there. -/
namespace Talmud.OgCooledAtTheSidesOfTheArk
open Catalog

def words : List String := ["ולטעמיך", "תיבה", "היכי", "סגיא", "ועוד", "עוג", "מלך", "הבשן", "היכא", "קאי", "אלא", "נס", "נעשה", "להם", "שנצטננו", "בצידי", "התיבה"]

abbrev arkMoves (boiling miracle : Bool) : Bool := !boiling || miracle
abbrev survived (insideArk cooledAtSides : Bool) : Bool := insideArk || cooledAtSides

def inPassage (p : Person) : Bool :=
  if p = «og» then decide ((words.drop 5).take 3 = ["עוג", "מלך", "הבשן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «og» = true ∧
     (words.drop 0).take 4 = ["ולטעמיך", "תיבה", "היכי", "סגיא"]) ∧
    (arkMoves true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (i : Bool) :
    (inPassage «og» = true ∧
     (words.drop 14).take 3 = ["שנצטננו", "בצידי", "התיבה"]) ∧
    (survived i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OgCooledAtTheSidesOfTheArk
