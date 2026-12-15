import VerifiedTalmud.Catalog
import VerifiedTalmud.PossessionAndTheProofOfRepossession
/-! 8b:19. Reuven and Shimon are illustrative parties. The title challenge follows on 9a. Use the parallel Bava Metzia 14b model for the separate guarantee question. Assume the claimants of Bava Kamma 9a:1. Use the possession test and the guarantee-based reimbursement test from Bava Metzia 14b. -/
namespace Talmud.AbayesSaleWithoutAGuarantee
open Catalog

def words : List String := ["ואמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות"]

abbrev speaker := «abaye»
abbrev withdraw := Talmud.PossessionAndTheProofOfRepossession.withdraw
abbrev refund := Talmud.PossessionAndTheProofOfRepossession.reimbursement

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["ואמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות"]) ∧
    (speaker = «abaye» ∧ words.drop 6 = ["שלא","באחריות"] ∧ refund false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 2 = ["שלא", "באחריות"]) ∧
    (withdraw p ≠ refund false d ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.AbayesSaleWithoutAGuarantee
