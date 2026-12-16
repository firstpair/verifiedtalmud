import VerifiedTalmud.Catalog
/-! 51b:11. The immediately following objection distinguishes the partner from those testifying against him. The flags identify the roles. The next line takes the partner’s penalty as the measure for the witnesses. The numbers label distinct penalties. -/
namespace Talmud.WhichPenaltyForTheWitnesses
open Catalog

def words : List String := ["זוממיה", "ובועלה", "בכלל", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "וגו'"]

abbrev witness193 (conspiring partner : Bool) := conspiring && !partner
abbrev measure193 (partner daughter : Nat) := (partner, daughter).1

theorem textualCase (c : Bool) :
    ((words.drop 0).take 3 = ["זוממיה", "ובועלה", "בכלל"]) ∧
    (witness193 c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p d : Nat) :
    ((words.drop 6).take 4 = ["ועשיתם", "לו", "כאשר", "זמם"]) ∧
    (p ≠ d → measure193 p d = p ∧ measure193 p d ≠ d) := by
  refine ⟨by decide, ?_⟩
  simp [measure193]

end Talmud.WhichPenaltyForTheWitnesses
