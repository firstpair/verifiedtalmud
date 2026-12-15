import VerifiedTalmud.Catalog
/-! 24b:1. Model the alternative attributed to the Rabbis. The finder holds the object pending a sufficient identification. The two flags mark arrival of the specified claimant and provision of a distinguishing sign. -/
namespace Talmud.NoAnnouncementAndContinuedCustody
open Catalog

def words : List String := ["ואיבעית", "אימא", "לעולם", "רבנן", "מי", "קתני", "הן", "שלו", "אינו", "חייב", "להכריז", "קתני", "ויניח", "וייתי", "ישראל", "ויהיב", "ביה", "סימנא", "ושקיל"]

inductive Outcome76 where
  | keepInTrust | returnToClaimant | own
  deriving DecidableEq
def custody76 (claimant sign : Bool) : Outcome76 := if claimant && sign then .returnToClaimant else .keepInTrust

theorem textualCase (c s : Bool) :
    ((words.drop 4).take 9 = ["מי", "קתני", "הן", "שלו", "אינו", "חייב", "להכריז", "קתני", "ויניח"]) ∧
    (custody76 c s ≠ .own) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (c s : Bool) :
    ((words.drop 13).take 6 = ["וייתי", "ישראל", "ויהיב", "ביה", "סימנא", "ושקיל"]) ∧
    (custody76 c s = .returnToClaimant ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.NoAnnouncementAndContinuedCustody
