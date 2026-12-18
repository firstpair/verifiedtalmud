import VerifiedTalmud.Catalog
/-! 56a:12. To find food; the flag says whether she stepped on the dung. Dung stuck to her foot and she died. -/
namespace Talmud.SheSteppedOnDung
open Catalog

def words : List String := ["הוה", "שליפא", "מסאנא", "אמרה", "איפוק", "ואחזי", "אי", "משכחנא", "מידי", "למיכל", "איתיב", "לה", "פרתא", "בכרעא", "ומתה"]

abbrev survived2518 (stepped : Bool) : Bool := !stepped

theorem textualCase  :
    ((words.drop 3).take 7 = ["אמרה", "איפוק", "ואחזי", "אי", "משכחנא", "מידי", "למיכל"]) ∧
    (survived2518 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["איתיב", "לה", "פרתא", "בכרעא", "ומתה"]) ∧
    (survived2518 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheSteppedOnDung
