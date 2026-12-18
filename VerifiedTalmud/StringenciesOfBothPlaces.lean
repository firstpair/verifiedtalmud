import VerifiedTalmud.Catalog
/-! 52a:4. The flags say whether the crop ceased in either place. Stringencies of both places. -/
namespace Talmud.StringenciesOfBothPlaces
open Catalog

def words : List String := ["כיוצא", "בו", "המוליך", "פירות", "שביעית", "וכו':", "ולית", "ליה", "לר'", "יהודה", "הא", "דתנן", "נותנין", "עליו", "חומרי", "המקום", "שיצא", "משם", "וחומרי", "המקום", "שהלך", "לשם"]

abbrev remove3105 (ceasedHere ceasedThere : Bool) : Bool := ceasedHere || ceasedThere

theorem textualCase  :
    ((words.drop 0).take 5 = ["כיוצא", "בו", "המוליך", "פירות", "שביעית"]) ∧
    (remove3105 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 10 = ["נותנין", "עליו", "חומרי", "המקום", "שיצא", "משם", "וחומרי", "המקום", "שהלך", "לשם"]) ∧
    (remove3105 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StringenciesOfBothPlaces
