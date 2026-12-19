import VerifiedTalmud.Catalog
/-! 88a:1–2. First degree. Asked. -/
namespace Talmud.LiquidsFromImpurities
open Catalog

def paragraph1 : List String := ["ואלו", "ואלו", "אין", "מטמאין", "ושאר", "כל", "הטמאין", "בין", "קלין", "בין", "חמורין", "משקין", "היוצאין", "מהן", "כמשקה", "הנוגע", "בהן", "ואלו", "ואלו", "תחלה", "חוץ", "מן", "המשקה", "שהוא", "אב", "הטומאה"]
def paragraph2 : List String := ["מאי", "קלין", "ומאי", "חמורין", "מאי", "לאו", "קלין", "שרץ", "וזב", "וחמורין", "מת", "לא", "קלין", "שרץ", "וחמורין", "זב"]

def words : List String := paragraph1 ++ paragraph2
abbrev first4358 : Bool := true

theorem textualCase  :
    ((words.drop 17).take 3 = ["ואלו", "ואלו", "תחלה"]) ∧
    (first4358 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["מאי", "לאו", "קלין", "שרץ", "וזב", "וחמורין", "מת"]) ∧
    (first4358 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiquidsFromImpurities
