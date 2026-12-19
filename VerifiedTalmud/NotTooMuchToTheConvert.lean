import VerifiedTalmud.Catalog
/-! 47b:1. Not too much. No pressing. -/
namespace Talmud.NotTooMuchToTheConvert
open Catalog

def words : List String := ["לא", "רוב", "טובה", "ולא", "רוב", "פורענות", "ואין", "מרבין", "עליו", "ואין", "מדקדקין", "עליו"]

abbrev excessive3794 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["לא", "רוב", "טובה", "ולא", "רוב", "פורענות"]) ∧
    (excessive3794 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["ואין", "מרבין", "עליו", "ואין", "מדקדקין", "עליו"]) ∧
    (excessive3794 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotTooMuchToTheConvert
