import VerifiedTalmud.Catalog
/-! 90a:19. The baraita orders the offerings. Last. -/
namespace Talmud.BullsRamsSheepGoats
open Catalog

def words : List String := ["תא", "שמע", "פרים", "קודמין", "לאילים", "ואילים", "קודמין", "לכבשים", "כבשים", "לשעירים"]

abbrev order2439 : List String := ["bulls","rams","sheep","goats"]

theorem textualCase  :
    ((words.drop 2).take 6 = ["פרים", "קודמין", "לאילים", "ואילים", "קודמין", "לכבשים"]) ∧
    (order2439.take 3 = ["bulls","rams","sheep"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 2 = ["כבשים", "לשעירים"]) ∧
    (order2439.getLast? = some "goats") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullsRamsSheepGoats
