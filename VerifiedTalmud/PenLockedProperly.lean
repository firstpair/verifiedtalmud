import VerifiedTalmud.Catalog
/-! 55b:1–2. The flag says whether locked properly. Liable. -/
namespace Talmud.PenLockedProperly
open Catalog

def paragraph1 : List String := ["מתני׳", "הכונס", "צאן", "לדיר", "ונעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "פטור", "לא", "נעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "חייב"]
def paragraph2 : List String := ["נפרצה", "בלילה", "או", "שפרצוה", "לסטים", "ויצאה", "והזיקה", "פטור", "הוציאוה", "לסטים", "לסטים", "חייבין"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable4272 (locked : Bool) : Bool := !locked

theorem textualCase  :
    ((words.drop 4).take 6 = ["ונעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "פטור"]) ∧
    (liable4272 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["לא", "נעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "חייב"]) ∧
    (liable4272 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PenLockedProperly
