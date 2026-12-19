import VerifiedTalmud.Catalog
/-! 52b:9. Asked. Yes. -/
namespace Talmud.NotPurgedMeansResidue
open Catalog

def words : List String := ["מאי", "שאין", "מזבח", "הפנימי", "ממרקן", "לאו", "אלו", "שיריים"]

abbrev residue4479 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מאי", "שאין", "מזבח", "הפנימי", "ממרקן"]) ∧
    (residue4479 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["לאו", "אלו", "שיריים"]) ∧
    (residue4479 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotPurgedMeansResidue
