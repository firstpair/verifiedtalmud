import VerifiedTalmud.Catalog
/-! 108b:4. The flag says whether the act is offering up, not slaughter. In offering up. -/
namespace Talmud.TwoOfferingALimb
open Catalog

def words : List String := ["חומר", "בהעלאה", "כו':"]

abbrev liable3128 (offeringUp : Bool) : Bool := offeringUp

theorem textualCase  :
    ((words.drop 0).take 1 = ["חומר"]) ∧
    (liable3128 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בהעלאה", "כו':"]) ∧
    (liable3128 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOfferingALimb
