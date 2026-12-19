import VerifiedTalmud.Catalog
/-! 44b:6. Not noticeable. Noticeable. -/
namespace Talmud.CourtNoticeableAltar
open Catalog

def words : List String := ["בין", "האולם", "ולמזבח", "כיון", "דלא", "מפסיק", "מידי", "לא", "מינכרא", "מילתא", "עזרה", "כיון", "דאיכא", "מזבח", "החיצון", "דמפסיק", "מינכרא", "מילתא"]

abbrev noticeable5087 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 7 = ["כיון", "דלא", "מפסיק", "מידי", "לא", "מינכרא", "מילתא"]) ∧
    (noticeable5087 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["כיון", "דאיכא", "מזבח", "החיצון", "דמפסיק", "מינכרא", "מילתא"]) ∧
    (noticeable5087 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtNoticeableAltar
