import VerifiedTalmud.Catalog
/-! 60a:15. Yes. On the road. -/
namespace Talmud.ComingOnTheRoad
open Catalog

def words : List String := ["היה", "בא", "בדרך:"]

abbrev road4660 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["היה", "בא"]) ∧
    (road4660 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["בדרך:"]) ∧
    (road4660 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComingOnTheRoad
