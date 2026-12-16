import VerifiedTalmud.Catalog
/-! 108a:1. Bar Padda begins with bulls and rams on 107b. Lambs and goats supply two further categories. The surplus from a purchase and the extra ma’a paid with a joint shekel have separate receptacles. -/
namespace Talmud.CompletingTheSixCollectionHorns
open Catalog

def words : List String := ["והכבשים", "והשעירים", "והמותרות", "והמעה"]

abbrev prior726 := ["bulls", "rams"]
abbrev rest726 := ["lambs", "goats", "surplus", "premium"]

theorem textualCase  :
    ((words.drop 0).take 2 = ["והכבשים", "והשעירים"]) ∧
    ((prior726 ++ rest726.take 2).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["והמותרות", "והמעה"]) ∧
    (rest726.drop 2 = ["surplus", "premium"] ∧ (prior726 ++ rest726).length = 6 ∧ (prior726 ++ rest726).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompletingTheSixCollectionHorns
