import VerifiedTalmud.Catalog
/-! 99b:1. Suspicion. His wife. -/
namespace Talmud.SuspicionOfHisWife
open Catalog

def words : List String := ["משום", "חשד", "אשתו:"]

abbrev suspicion4424 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["משום", "חשד"]) ∧
    (suspicion4424 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["אשתו:"]) ∧
    (suspicion4424 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspicionOfHisWife
