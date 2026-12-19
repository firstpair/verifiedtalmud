import VerifiedTalmud.Catalog
/-! 58b:1. Parallel. Only for brothers. -/
namespace Talmud.FatherLikeMotherBrothers
open Catalog

def words : List String := ["אביו", "דומיא", "דאמו", "ואמו", "דומיא", "דאביו", "לא", "משכחת", "לה", "אלא", "באחווה"]

abbrev brotherhood4647 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אביו", "דומיא", "דאמו", "ואמו", "דומיא", "דאביו"]) ∧
    (brotherhood4647 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["לא", "משכחת", "לה", "אלא", "באחווה"]) ∧
    (brotherhood4647 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherLikeMotherBrothers
