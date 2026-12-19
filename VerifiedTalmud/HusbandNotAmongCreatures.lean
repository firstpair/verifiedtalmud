import VerifiedTalmud.Catalog
/-! 83b:8. No. She may benefit. -/
namespace Talmud.HusbandNotAmongCreatures
open Catalog

def words : List String := ["ר\"נ", "אמר", "לעולם", "בעל", "לאו", "בכלל", "בריות", "הוא", "והכי", "קתני", "נתגרשה", "יכולה", "ליהנות", "בלקט", "שכחה", "ופאה"]

abbrev included3554 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 6 = ["לעולם", "בעל", "לאו", "בכלל", "בריות", "הוא"]) ∧
    (included3554 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["נתגרשה", "יכולה", "ליהנות", "בלקט", "שכחה", "ופאה"]) ∧
    (included3554 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandNotAmongCreatures
