import VerifiedTalmud.Catalog
/-! 93b:4–5. The flag says whether a new vessel. Pays as when stolen. -/
namespace Talmud.PlanedWoodShapedWool
open Catalog

def paragraph4 : List String := ["גמ׳", "אמרי", "עצים", "ועשאן", "כלים", "אין", "שיפן", "לא", "צמר", "ועשאן", "בגדים", "אין", "ליבנן", "לא"]
def paragraph5 : List String := ["ורמינהי", "גזל", "עצים", "ושיפן", "אבנים", "וסיתתן", "צמר", "וליבנן", "פשתן", "ונקהו", "משלם", "כשעת", "הגזלה"]

def words : List String := paragraph4 ++ paragraph5
abbrev change4093 (vessel : Bool) : Bool := vessel

theorem textualCase  :
    ((words.drop 2).take 6 = ["עצים", "ועשאן", "כלים", "אין", "שיפן", "לא"]) ∧
    (change4093 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["גזל", "עצים", "ושיפן"]) ∧
    (change4093 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlanedWoodShapedWool
