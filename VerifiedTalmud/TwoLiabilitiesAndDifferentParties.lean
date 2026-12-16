import VerifiedTalmud.Catalog
/-! 74a:6. The question suggests limiting the exemption to liabilities involving the same person. Compare it with the reply that the identity of the owner does not change this exemption. Rava’s example in the next paragraph includes property of a third party. The exemption still applies there under the response. -/
namespace Talmud.TwoLiabilitiesAndDifferentParties
open Catalog

def words : List String := ["דילמא", "שאני", "הכא", "דמיתה", "לזה", "ותשלומין", "לזה"]

abbrev proposed817 (severe sameParty : Bool) := !(severe && sameParty)
abbrev answer817 (severe : Bool) := !severe

theorem textualCase (s p : Bool) :
    ((words.drop 0).take 7 = ["דילמא", "שאני", "הכא", "דמיתה", "לזה", "ותשלומין", "לזה"]) ∧
    (proposed817 s p ≠ answer817 s ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence  :
    ((words.drop 3).take 4 = ["דמיתה", "לזה", "ותשלומין", "לזה"]) ∧
    (proposed817 true false = true ∧ answer817 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLiabilitiesAndDifferentParties
