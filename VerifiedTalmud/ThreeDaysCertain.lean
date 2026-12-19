import VerifiedTalmud.Catalog
/-! 96a:1. Asked. Three days certain. -/
namespace Talmud.ThreeDaysCertain
open Catalog

def words : List String := ["דתניא", "הבודק", "את", "החבית", "להיות", "מפריש", "עליה", "תרומה", "והולך", "ואחר", "כך", "נמצאת", "חומץ", "כל", "ג'", "יום", "ודאי", "מכאן", "ואילך", "ספק"]

abbrev certainDays4089 : Nat := 3

theorem textualCase  :
    ((words.drop 9).take 4 = ["ואחר", "כך", "נמצאת", "חומץ"]) ∧
    (certainDays4089 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["כל", "ג'", "יום", "ודאי", "מכאן", "ואילך", "ספק"]) ∧
    (certainDays4089 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDaysCertain
