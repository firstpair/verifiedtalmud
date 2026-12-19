import VerifiedTalmud.Catalog
/-! 41b:1. Not written. Yes. -/
namespace Talmud.LobeAndKidneys
open Catalog

def words : List String := ["אבל", "יותרת", "ושתי", "כליות", "דלא", "כתיבן", "בגופיה", "אימא", "לא", "קא", "משמע", "לן:"]

abbrev taught4148 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "יותרת", "ושתי", "כליות"]) ∧
    (taught4148 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["דלא", "כתיבן", "בגופיה", "אימא", "לא", "קא", "משמע", "לן:"]) ∧
    (taught4148 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LobeAndKidneys
