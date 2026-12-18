import VerifiedTalmud.Catalog
/-! 5b:6. The flag says whether he stood still. When he stands. -/
namespace Talmud.NotLiableUntilHeStands
open Catalog

def words : List String := ["א\"ר", "אבין", "א\"ר", "אילעאי", "א\"ר", "יוחנן", "היה", "טעון", "אוכלים", "ומשקין", "ונכנס", "ויוצא", "כל", "היום", "כולו", "אינו", "חייב", "עד", "שיעמוד"]

abbrev liable3366 (stood : Bool) : Bool := stood

theorem textualCase  :
    ((words.drop 6).take 9 = ["היה", "טעון", "אוכלים", "ומשקין", "ונכנס", "ויוצא", "כל", "היום", "כולו"]) ∧
    (liable3366 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["אינו", "חייב", "עד", "שיעמוד"]) ∧
    (liable3366 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotLiableUntilHeStands
