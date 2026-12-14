import VerifiedTalmud.Catalog
/-! 4a:1–2. The first flag says it was broken intentionally, the second that the violation involved an act. Intentional violation brings lashes, unwitting violation a sliding-scale offering. No: not eating is no act, so no lashes. -/
namespace Talmud.LashesOnlyForAnOathWithAnAct
open Catalog

def paragraph1 : List String := ["אינו", "חייב", "אלא", "אחת", "זו", "היא", "שבועת", "ביטוי", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "קרבן", "עולה", "ויורד"]
def paragraph2 : List String := ["זו", "היא", "דחייבין", "על", "זדונה", "מכות", "אבל", "אוכל", "ולא", "אכל", "לא", "לקי"]

def words : List String := paragraph1 ++ paragraph2
abbrev lashed (intentional withAct : Bool) : Bool := intentional && withAct

theorem textualCase  :
    ((words.drop 4).take 13 = ["זו", "היא", "שבועת", "ביטוי", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "קרבן", "עולה", "ויורד"]) ∧
    (lashed true true = true ∧ lashed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 23).take 6 = ["אבל", "אוכל", "ולא", "אכל", "לא", "לקי"]) ∧
    (lashed a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LashesOnlyForAnOathWithAnAct
