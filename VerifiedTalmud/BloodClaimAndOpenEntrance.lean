import VerifiedTalmud.Catalog
/-! 36b:1. The first flag marks a claim of no blood, the second that the bride is a grown woman. A claim of no blood can cost her the contract even then. The baraita deals with a claim of an open entrance, which has no force for a grown woman, whose hymen may be gone. -/
namespace Talmud.BloodClaimAndOpenEntrance
open Catalog

def words : List String := ["אי", "דקא", "טעין", "טענת", "דמים", "הכי", "נמי", "הכא", "במאי", "עסקינן", "דקטעין", "טענת", "פתח", "פתוח:"]

abbrev claimWorks (bloodClaim adult : Bool) : Bool := bloodClaim || !adult

theorem textualCase (a : Bool) :
    ((words.drop 1).take 4 = ["דקא", "טעין", "טענת", "דמים"]) ∧
    (claimWorks true a = true ∧ claimWorks false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b a : Bool) :
    ((words.drop 10).take 3 = ["דקטעין", "טענת", "פתח"]) ∧
    (claimWorks false true = false ∧ (claimWorks b a = false ↔ b = false ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.BloodClaimAndOpenEntrance
