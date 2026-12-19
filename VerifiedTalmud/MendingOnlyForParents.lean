import VerifiedTalmud.Catalog
/-! 22b:19. Raised. Only for mending. -/
namespace Talmud.MendingOnlyForParents
open Catalog

def words : List String := ["מיתיבי", "לא", "הושוו", "לאביו", "ולאמו", "אלא", "לאיחוי", "בלבד"]

abbrev equal3649 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["מיתיבי"]) ∧
    (equal3649 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 7 = ["לא", "הושוו", "לאביו", "ולאמו", "אלא", "לאיחוי", "בלבד"]) ∧
    (equal3649 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MendingOnlyForParents
