import VerifiedTalmud.Catalog
/-! 61b:1. The alternatives are a permanent channel and a rain pool. Shmuel includes pools while Rabbi Yohanan requires the channel in this comparison. The concluding phrase explains the narrower view of the pools. Both readings still accept the larger permanent channel. -/
namespace Talmud.PoolsAndTheDivisionOfAField
open Catalog

def words : List String := ["באגני", "דארעא", "מקרו:"]

abbrev divides498 (permitsPools channel : Bool) := channel || permitsPools

theorem textualCase (c : Bool) :
    ((words.drop 0).take 2 = ["באגני", "דארעא"]) ∧
    (divides498 true c ≠ divides498 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 2).take 1 = ["מקרו:"]) ∧
    (divides498 p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PoolsAndTheDivisionOfAField
