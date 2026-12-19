import VerifiedTalmud.Catalog
/-! 3a:1. Not taught. Difficult. -/
namespace Talmud.ExemptButForbiddenClause
open Catalog

def words : List String := ["בבא", "דרישא", "פטור", "ומותר", "לא", "קתני", "אלא", "בבא", "דסיפא", "דפטור", "אבל", "אסור", "קשיא"]

abbrev difficult5374 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["בבא", "דרישא", "פטור", "ומותר", "לא", "קתני"]) ∧
    (difficult5374 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אלא", "בבא", "דסיפא", "דפטור", "אבל", "אסור", "קשיא"]) ∧
    (difficult5374 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptButForbiddenClause
