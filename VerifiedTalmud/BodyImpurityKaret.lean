import VerifiedTalmud.Catalog
/-! 24b:4. The flag says whether bodily. Negative command. -/
namespace Talmud.BodyImpurityKaret
open Catalog

def words : List String := ["התם", "טומאת", "הגוף", "בכרת", "הכא", "טומאת", "בשר", "בלאו"]

abbrev karet4961 (body : Bool) : Bool := body

theorem textualCase  :
    ((words.drop 0).take 4 = ["התם", "טומאת", "הגוף", "בכרת"]) ∧
    (karet4961 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["הכא", "טומאת", "בשר", "בלאו"]) ∧
    (karet4961 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BodyImpurityKaret
