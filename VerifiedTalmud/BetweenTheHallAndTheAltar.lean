import VerifiedTalmud.Catalog
/-! 36a:1. The flag says whether the area between counts as north. Between the hall and altar is north. -/
namespace Talmud.BetweenTheHallAndTheAltar
open Catalog

def words : List String := ["גמ׳", "מאן", "שמעת", "לי'", "דאמר", "בין", "האולם", "ולמזבח", "צפון", "רבי"]

abbrev north2799 (between : Bool) : Bool := between

theorem textualCase  :
    ((words.drop 1).take 4 = ["מאן", "שמעת", "לי'", "דאמר"]) ∧
    (north2799 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["בין", "האולם", "ולמזבח", "צפון"]) ∧
    (north2799 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetweenTheHallAndTheAltar
