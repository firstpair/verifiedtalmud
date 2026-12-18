import VerifiedTalmud.Catalog
/-! 54b:6. The flag says whether the day is Yom Kippur rather than the Ninth of Av. It is permitted. -/
namespace Talmud.NinthOfAvAndYomKippur
open Catalog

def words : List String := ["נימא", "מסייע", "ליה", "אין", "בין", "תשעה", "באב", "ליום", "הכיפורים", "אלא", "שזה", "ספיקו", "אסור", "וזה", "ספיקו", "מותר"]

abbrev uncertaintyForbidden2328 (yomKippur : Bool) := yomKippur

theorem textualCase  :
    ((words.drop 10).take 3 = ["שזה", "ספיקו", "אסור"]) ∧
    (uncertaintyForbidden2328 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["וזה", "ספיקו", "מותר"]) ∧
    (uncertaintyForbidden2328 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NinthOfAvAndYomKippur
