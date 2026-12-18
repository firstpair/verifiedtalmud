import VerifiedTalmud.Catalog
/-! 40a:3. This is what is meant. One matter with two reasons. -/
namespace Talmud.OneMatterTwoReasons
open Catalog

def words : List String := ["א\"ל", "הכי", "קאמר", "חדא", "דאית", "ביה", "תרתי", "טעמא"]

abbrev reasons2846 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["א\"ל", "הכי", "קאמר"]) ∧
    (reasons2846 > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["חדא", "דאית", "ביה", "תרתי", "טעמא"]) ∧
    (reasons2846 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneMatterTwoReasons
