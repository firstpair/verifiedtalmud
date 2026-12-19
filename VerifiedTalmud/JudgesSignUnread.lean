import VerifiedTalmud.Catalog
/-! 109b:1. Sign. Even so. -/
namespace Talmud.JudgesSignUnread
open Catalog

def words : List String := ["אבל", "הדיינין", "חותמים", "אע\"פ", "שלא", "קראוהו:"]

abbrev sign4205 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אבל", "הדיינין", "חותמים"]) ∧
    (sign4205 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["אע\"פ", "שלא", "קראוהו:"]) ∧
    (sign4205 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesSignUnread
