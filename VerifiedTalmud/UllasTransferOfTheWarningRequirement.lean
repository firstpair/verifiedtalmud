import VerifiedTalmud.Catalog
/-! 41a:1. Ulla’s argument begins on 40b. He applies the requirement to court-imposed lashes, distinguishing the heavenly sanction discussed in the verse. Other procedural conditions are grouped separately. The transfer establishes necessity. It does not dispense with the remaining requirements. -/
namespace Talmud.UllasTransferOfTheWarningRequirement
open Catalog

def words : List String := ["תנהו", "ענין", "למלקות"]

abbrev eligible813 (warned otherConditions : Bool) := warned && otherConditions

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["תנהו", "ענין", "למלקות"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["תנהו", "ענין", "למלקות"]) ∧
    (eligible813 false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["תנהו", "ענין", "למלקות"]) ∧
    (eligible813 true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UllasTransferOfTheWarningRequirement
