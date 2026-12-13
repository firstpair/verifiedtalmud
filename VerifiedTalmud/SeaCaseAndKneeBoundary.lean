import VerifiedTalmud.Catalog
/-! 120b:8–9. In the reported sea case, classify the two locations as on the upper or lower side of the knee. The upper case alone permits reliance on this evidence. Compare reliance on this water-specific precedent with using the upper-side test everywhere. Outside the water case the model withholds this inference, leaving other grounds open. -/
namespace Talmud.SeaCaseAndKneeBoundary
open Catalog

def paragraph8 : List String := ["ומי", "מצית", "לאוקומי", "כר\"ש", "בן", "אלעזר", "והא", "קתני", "סיפא", "מעשה", "בעסיא", "באחד", "ששילשלוהו", "לים", "ולא", "עלתה", "בידם", "אלא", "רגלו", "ואמרו", "חכמים", "מן", "הארכובה", "ולמעלה", "תנשא", "מן", "הארכובה", "ולמטה", "לא", "תנשא"]
def paragraph9 : List String := ["שאני", "מיא", "דמרזו", "מכה"]

def words : List String := paragraph8 ++ paragraph9
def evidence (water above : Bool) := water && above

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 3 = ["כר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (upper : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 21).take 4 = ["מן", "הארכובה", "ולמעלה", "תנשא"] ∧
     (words.drop 25).take 5 = ["מן", "הארכובה", "ולמטה", "לא", "תנשא"]) ∧
    (evidence true upper = true ↔ upper = true) := by
  refine ⟨by decide, ?_⟩
  cases upper <;> decide

theorem consequence (water upper : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 30).take 4 = ["שאני", "מיא", "דמרזו", "מכה"]) ∧
    (evidence water upper ≠ upper ↔ water = false ∧ upper = true) := by
  refine ⟨by decide, ?_⟩
  cases water <;> cases upper <;> decide

end Talmud.SeaCaseAndKneeBoundary
