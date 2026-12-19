import VerifiedTalmud.Catalog
/-! 16a:18. To the Sanhedrin. Consult the Urim and Tummim. -/
namespace Talmud.UrimForTheSanhedrin
open Catalog

def words : List String := ["ודילמא", "לסנהדרי", "הוא", "דקאמר", "להו", "רחמנא", "דלישיילו", "באורים", "ותומים"]

abbrev consult3656 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ודילמא", "לסנהדרי", "הוא", "דקאמר", "להו", "רחמנא"]) ∧
    (consult3656 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["דלישיילו", "באורים", "ותומים"]) ∧
    (consult3656 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UrimForTheSanhedrin
