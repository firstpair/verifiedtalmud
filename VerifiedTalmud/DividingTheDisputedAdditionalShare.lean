import VerifiedTalmud.Catalog
/-! 126a:1. The continuation from 125b concerns the additional share alone. Measure that disputed amount in half-units so an equal division is exact. Add the ordinary entitlement separately. Only half the disputed increment joins the firstborn’s base. -/
namespace Talmud.DividingTheDisputedAdditionalShare
open Catalog

def words : List String := ["ומלוה", "שעמו", "פלגי"]

abbrev split488 (total first brothers : Nat) := first + brothers = total ∧ first = brothers

theorem textualCase (n f b : Nat) :
    ((words.drop 0).take 2 = ["ומלוה", "שעמו"]) ∧
    (split488 (2*n) f b ↔ f = n ∧ b = n) := by
  refine ⟨by decide, ?_⟩
  unfold split488
  omega

theorem consequence (n f b base : Nat) :
    ((words.drop 2).take 1 = ["פלגי"]) ∧
    (split488 (2*n) f b → 2*(base+f) = 2*base + 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold split488
  omega

end Talmud.DividingTheDisputedAdditionalShare
