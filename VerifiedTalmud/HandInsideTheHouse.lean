import VerifiedTalmud.Catalog
/-! 43a:1. Impure. Impure. -/
namespace Talmud.HandInsideTheHouse
open Catalog

def words : List String := ["בבית", "נמי", "כיון", "דאעיל", "ידיה", "איסתאב", "כי", "עייל", "כולי", "האי", "טמא", "הוא"]

abbrev impure4366 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["בבית", "נמי", "כיון", "דאעיל", "ידיה", "איסתאב"]) ∧
    (impure4366 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["כי", "עייל", "כולי", "האי", "טמא", "הוא"]) ∧
    (impure4366 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandInsideTheHouse
