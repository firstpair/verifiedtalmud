import VerifiedTalmud.Catalog
/-! 73b:12. The first flag marks a field left fallow, the second that this was in his control. He pays as for the best yield. There leaving it fallow was in his hands; where it is not, the obligation does not follow. -/
namespace Talmud.FallowFieldInHisControl
open Catalog

def words : List String := ["ולרב", "אשי", "מאי", "שנא", "מהא", "דתנן", "אם", "אוביר", "ולא", "אעביד", "אשלם", "במיטבא", "התם", "בידו"]

abbrev owesBest (leftFallow inHisControl : Bool) : Bool := leftFallow && inHisControl

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["ולרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["אם", "אוביר", "ולא", "אעביד", "אשלם", "במיטבא"]) ∧
    (owesBest true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 2 = ["התם", "בידו"]) ∧
    (owesBest l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FallowFieldInHisControl
