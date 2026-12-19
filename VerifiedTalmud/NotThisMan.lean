import VerifiedTalmud.Catalog
/-! 24a:15. Not this man. Like this man. -/
namespace Talmud.NotThisMan
open Catalog

def words : List String := ["קרי", "עליה", "לית", "דין", "בר", "אינש", "איכא", "דאמרי", "כגון", "דין", "בר", "נש"]

abbrev versions4931 : Nat := 2

theorem textualCase  :
    ((words.drop 2).take 4 = ["לית", "דין", "בר", "אינש"]) ∧
    (versions4931 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["איכא", "דאמרי", "כגון", "דין", "בר", "נש"]) ∧
    (versions4931 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotThisMan
