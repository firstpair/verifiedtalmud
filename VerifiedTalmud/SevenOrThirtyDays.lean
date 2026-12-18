import VerifiedTalmud.Catalog
/-! 17a:1. Seven. Thirty. -/
namespace Talmud.SevenOrThirtyDays
open Catalog

def words : List String := ["וחד", "אמר", "שבעה", "ואמרי", "לה", "שלשים"]

abbrev versions2873 : List Nat := [7,30]

theorem textualCase  :
    ((words.drop 0).take 3 = ["וחד", "אמר", "שבעה"]) ∧
    (versions2873.head? = some 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ואמרי", "לה", "שלשים"]) ∧
    (versions2873.getLast? = some 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenOrThirtyDays
