import VerifiedTalmud.Catalog
/-! 126a:3. The objection compares Rabbi Yosei’s prior no-ascent rule with the report below about an inward source beneath the lintel. Assume for the question that the same mechanism applies. The outward position leaves the house pure, compatible with the prior inference. -/
namespace Talmud.YoseiAgainstHisOwnStatement
open Catalog

def words : List String := ["ורמי", "דר'", "יוסי", "אדר'", "יוסי"]

abbrev threshold599 (inward : Bool) := inward
abbrev hidden599 := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["ורמי", "דר'", "יוסי", "אדר'", "יוסי"]) ∧
    (threshold599 i ≠ hidden599 ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 2 = ["אדר'", "יוסי"]) ∧
    (threshold599 false = hidden599) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseiAgainstHisOwnStatement
