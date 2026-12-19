import VerifiedTalmud.Catalog
/-! 12a:19. Like movables. Why needed. -/
namespace Talmud.SlavesLikeMovables
open Catalog

def words : List String := ["וליטעמיך", "להך", "לישנא", "דאמר", "עבדי", "כמטלטלין", "דמי", "למה", "לי", "עומד", "בתוכה"]

abbrev needed4719 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 3 = ["עבדי", "כמטלטלין", "דמי"]) ∧
    (needed4719 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["למה", "לי", "עומד", "בתוכה"]) ∧
    (needed4719 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlavesLikeMovables
