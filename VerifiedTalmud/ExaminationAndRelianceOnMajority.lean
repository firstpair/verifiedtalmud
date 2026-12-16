import VerifiedTalmud.Catalog
/-! 12a:1. In the cases where examination is impossible, the suggested reading permits reliance on the majority. The same distinction could apply to the Rabbis. Evidence from unavoidable cases need not authorize bypassing inspection. -/
namespace Talmud.ExaminationAndRelianceOnMajority
open Catalog

def words : List String := ["פסח", "וקדשים", "מאי", "איכא", "למימר", "אלא", "היכא", "דאפשר", "אפשר", "היכא", "דלא", "אפשר", "לא", "אפשר", "ה\"נ", "היכא", "דאפשר", "אפשר", "היכא", "דלא", "אפשר", "לא", "אפשר:"]

abbrev rely568 (canCheck : Bool) := !canCheck

theorem textualCase  :
    ((words.drop 0).take 5 = ["פסח", "וקדשים", "מאי", "איכא", "למימר"]) ∧
    (rely568 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 14).take 9 = ["ה\"נ", "היכא", "דאפשר", "אפשר", "היכא", "דלא", "אפשר", "לא", "אפשר:"]) ∧
    (rely568 c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ExaminationAndRelianceOnMajority
