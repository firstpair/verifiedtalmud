import VerifiedTalmud.Catalog
/-! 71a:6. Say. Man man. -/
namespace Talmud.ManManIncludes
open Catalog

def words : List String := ["אימא", "ולא", "ערלות", "הא", "כתיב", "איש", "איש"]

abbrev included4753 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אימא", "ולא", "ערלות"]) ∧
    (included4753 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["הא", "כתיב", "איש", "איש"]) ∧
    (included4753 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManManIncludes
