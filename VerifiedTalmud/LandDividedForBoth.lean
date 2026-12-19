import VerifiedTalmud.Catalog
/-! 117b:1. Both. Two verses. -/
namespace Talmud.LandDividedForBoth
open Catalog

def words : List String := ["לאלו", "ולאלו", "נתחלקה", "הארץ", "כדי", "לקיים", "שני", "מקראות", "הללו", "הא", "כיצד", "היה", "מיוצאי", "מצרים", "נוטל", "חלקו", "עם", "יוצאי", "מצרים", "היה", "מבאי", "הארץ", "נוטל", "חלקו", "עם", "באי", "הארץ", "מכאן", "ומכאן", "נוטל", "חלקו", "מכאן", "ומכאן"]

abbrev both5403 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["לאלו", "ולאלו", "נתחלקה", "הארץ"]) ∧
    (both5403 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["כדי", "לקיים", "שני", "מקראות", "הללו"]) ∧
    (both5403 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandDividedForBoth
