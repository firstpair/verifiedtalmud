import VerifiedTalmud.Catalog
/-! 153b:7. The Sages put the burden on the claimant. Assume a demand for property held by the giver and hold all requirements other than sufficient proof fixed. Model retention as absence of a successful transfer. Even with a claim, the holder retains possession if the claimant fails to prove it. -/
namespace Talmud.TheClaimantAndPresentPossession
open Catalog

def words : List String := ["וחכמים", "אומרים", "המוציא", "מחבירו", "עליו", "הראיה", "וכו':"]

abbrev transfer2121 (claim proof : Bool) := claim && proof

theorem textualCase (c p : Bool) :
    ((words.drop 0).take 6 = ["וחכמים", "אומרים", "המוציא", "מחבירו", "עליו", "הראיה"]) ∧
    (transfer2121 c p ≠ c ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (c p : Bool) :
    ((words.drop 2).take 5 = ["המוציא", "מחבירו", "עליו", "הראיה", "וכו':"]) ∧
    (transfer2121 c p = false ↔ c = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.TheClaimantAndPresentPossession
