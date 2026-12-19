import VerifiedTalmud.Catalog
/-! 12b:11. Liable. Liable. -/
namespace Talmud.FatBloodPiggulNotar
open Catalog

def words : List String := ["אכל", "חלב", "ודם", "פיגול", "ונותר", "חייב", "כו':"]

abbrev liable3784 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אכל", "חלב", "ודם"]) ∧
    (liable3784 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["פיגול", "ונותר", "חייב", "כו':"]) ∧
    (liable3784 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatBloodPiggulNotar
