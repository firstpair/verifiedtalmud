import VerifiedTalmud.Catalog
/-! 168a:16. Read the two opening words as the negative ruling on Rabbi Yosei. Use the aligned explanation that Yosei would bind the asmakhta. Hold an otherwise binding unconditional commitment fixed as a control. -/
namespace Talmud.ClosingRejectionOfYoseiOnAsmakhta
open Catalog

def words : List String := ["ואין", "הלכה", "כרבי", "יוסי:"]

abbrev dissent := «rabbi-yose-b-chalafta»
abbrev verdict := words.take 2
abbrev binding (followYosei contingent : Bool) := !contingent || followYosei

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["כרבי", "יוסי:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["ואין", "הלכה", "כרבי", "יוסי:"]) ∧
    (dissent = «rabbi-yose-b-chalafta» ∧ verdict = ["ואין","הלכה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["ואין", "הלכה", "כרבי", "יוסי:"]) ∧
    (binding false c ≠ binding true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ClosingRejectionOfYoseiOnAsmakhta
