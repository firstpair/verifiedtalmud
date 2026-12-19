import VerifiedTalmud.Catalog
/-! 104b:16–17. Asked. The flag says which view; liable. -/
namespace Talmud.CreepingThingInTemple
open Catalog

def paragraph16 : List String := ["אלא", "כהני", "תנאי", "דתנן", "מהיכן", "מוציאין", "אותו", "כו'"]
def paragraph17 : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמאן", "דאמר", "מעזרה", "לא", "קסבר", "המכניס", "שרץ", "למקדש", "פטור", "ומאן", "דאמר", "מכולה", "עזרה", "קסבר", "חייב"]

def words : List String := paragraph16 ++ paragraph17
abbrev liable4889 (wholeCourt : Bool) : Bool := wholeCourt

theorem textualCase  :
    ((words.drop 4).take 3 = ["מהיכן", "מוציאין", "אותו"]) ∧
    (liable4889 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["ומאן", "דאמר", "מכולה", "עזרה", "קסבר", "חייב"]) ∧
    (liable4889 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreepingThingInTemple
