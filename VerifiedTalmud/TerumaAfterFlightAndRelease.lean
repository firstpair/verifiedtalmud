import VerifiedTalmud.Catalog
/-! 13a:1. In the argument continued from 12b, flight and marital rebellion leave the underlying relationship intact. Eligibility concerns teruma from another source. Among the three cases only release removes the entitlement altogether. The comparison isolates this particular detriment. -/
namespace Talmud.TerumaAfterFlightAndRelease
open Catalog

def words : List String := ["ומה", "אילו", "עבד", "כהן", "שברח", "ואשת", "כהן", "שמרדה", "על", "בעלה", "הלא", "אוכלים", "בתרומה", "וזה", "אינו", "אוכל"]

inductive Case169 where | flight | rebellion | release deriving DecidableEq
open Case169
abbrev eligible169 (c : Case169) := c != release

theorem textualCase  :
    ((words.drop 2).take 11 = ["עבד", "כהן", "שברח", "ואשת", "כהן", "שמרדה", "על", "בעלה", "הלא", "אוכלים", "בתרומה"]) ∧
    (eligible169 flight = true ∧ eligible169 rebellion = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Case169) :
    ((words.drop 10).take 6 = ["הלא", "אוכלים", "בתרומה", "וזה", "אינו", "אוכל"]) ∧
    (eligible169 c = false ↔ c = release) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TerumaAfterFlightAndRelease
