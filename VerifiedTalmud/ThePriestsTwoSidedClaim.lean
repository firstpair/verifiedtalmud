import VerifiedTalmud.Catalog
/-! 132a:20. Assume the gifts are part of the whole. Under the proposed argument either classification supports at least their value. This is an objection to the exemption. If the whole exceeds the gifts, the ordinary animal branch fails to support a claim to the whole. -/
namespace Talmud.ThePriestsTwoSidedClaim
open Catalog

def words : List String := ["גמ׳", "ואמאי", "יבא", "עליו", "כהן", "משני", "צדדין", "ולימא", "ליה", "אי", "בכור", "הוא", "כוליה", "דידי", "הוא", "ואי", "לאו", "בכור", "הוא", "הב", "לי", "מתנתאי"]

abbrev claim346 (firstborn : Bool) (whole gifts : Nat) := if firstborn then whole else gifts

theorem textualCase (g w : Nat) :
    ((words.drop 9).take 13 = ["אי", "בכור", "הוא", "כוליה", "דידי", "הוא", "ואי", "לאו", "בכור", "הוא", "הב", "לי", "מתנתאי"]) ∧
    (g ≤ w → g ≤ claim346 true w g ∧ g ≤ claim346 false w g) := by
  refine ⟨by decide, ?_⟩
  simp [claim346]

theorem consequence (g w : Nat) :
    ((words.drop 9).take 13 = ["אי", "בכור", "הוא", "כוליה", "דידי", "הוא", "ואי", "לאו", "בכור", "הוא", "הב", "לי", "מתנתאי"]) ∧
    (g < w → claim346 false w g < claim346 true w g) := by
  refine ⟨by decide, ?_⟩
  simp [claim346]

end Talmud.ThePriestsTwoSidedClaim
