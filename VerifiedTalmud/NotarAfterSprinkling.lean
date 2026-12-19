import VerifiedTalmud.Catalog
/-! 12a:1. After. After sprinkling. -/
namespace Talmud.NotarAfterSprinkling
open Catalog

def words : List String := ["הא", "נותר", "ופיגול", "לאחר", "זריקת", "דמים", "הוא"]

abbrev after4121 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "נותר", "ופיגול"]) ∧
    (after4121 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["לאחר", "זריקת", "דמים", "הוא"]) ∧
    (after4121 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotarAfterSprinkling
