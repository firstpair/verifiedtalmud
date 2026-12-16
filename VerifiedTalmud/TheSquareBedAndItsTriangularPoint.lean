import VerifiedTalmud.Catalog
/-! 86a:1. Ravina’s challenge to Rav Ashi starts on 85b. The aligned reply allows the independently demarcated rows in the circle case even without a square. Without the alternative row distinction, a triangular extension supplies this demarcation precisely when it projects from a square bed. -/
namespace Talmud.TheSquareBedAndItsTriangularPoint
open Catalog

def words : List String := ["כטבלא", "מרובעת", "כטבלא", "הוא", "דשרי", "הא", "לאו", "הכי", "אסור", "התם", "לאקולי", "בה", "קולא", "אחרינא", "להתיר", "ראש", "תור", "היוצא", "הימנה:"]

abbrev distinct860 (square point crossed : Bool) := crossed || (square && point)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 5 = ["התם", "לאקולי", "בה", "קולא", "אחרינא"]) else
  false

theorem textualCase (point crossed : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 9 = ["כטבלא", "מרובעת", "כטבלא", "הוא", "דשרי", "הא", "לאו", "הכי", "אסור"]) ∧
    (distinct860 false point crossed = true ↔ crossed = true) := by
  refine ⟨by decide, ?_⟩
  cases point <;> cases crossed <;> decide

theorem consequence (square : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 14).take 5 = ["להתיר", "ראש", "תור", "היוצא", "הימנה:"]) ∧
    (distinct860 square true false = true ↔ square = true) := by
  refine ⟨by decide, ?_⟩
  cases square <;> decide

end Talmud.TheSquareBedAndItsTriangularPoint
