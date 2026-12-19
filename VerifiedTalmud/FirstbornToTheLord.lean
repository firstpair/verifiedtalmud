import VerifiedTalmud.Catalog
/-! 4b:8. Need a vowable thing. Included by to the Lord. -/
namespace Talmud.FirstbornToTheLord
open Catalog

def words : List String := ["לא", "דכולי", "עלמא", "בעינן", "דבר", "הנידר", "ושאני", "גבי", "בכור", "דכתיב", "ביה", "(במדבר", "ל,", "ג)", "לה'", "לרבות", "את", "הבכור"]

abbrev includes3997 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["דכולי", "עלמא", "בעינן", "דבר", "הנידר"]) ∧
    (includes3997 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["לה'", "לרבות", "את", "הבכור"]) ∧
    (includes3997 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornToTheLord
