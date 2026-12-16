import VerifiedTalmud.Catalog
/-! 13b:11. Either state is compatible with the allowance to reveal the face. Exposing the feet before the Master is excluded by the stated standard of conduct. -/
namespace Talmud.AngelicDecorumBeforeTheMaster
open Catalog

def words : List String := ["הכי", "השתא", "בשלמא", "אפיה", "אורח", "ארעא", "לגלויי", "קמיה", "רביה", "כרעיה", "לאו", "אורח", "ארעא", "לגלויי", "קמיה", "רביה"]

abbrev compatible577 (face exposed : Bool) := !exposed || face

theorem textualCase (e : Bool) :
    ((words.drop 2).take 7 = ["בשלמא", "אפיה", "אורח", "ארעא", "לגלויי", "קמיה", "רביה"]) ∧
    (compatible577 true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 9).take 7 = ["כרעיה", "לאו", "אורח", "ארעא", "לגלויי", "קמיה", "רביה"]) ∧
    (compatible577 true e ≠ compatible577 false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AngelicDecorumBeforeTheMaster
