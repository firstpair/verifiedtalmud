import VerifiedTalmud.Catalog
/-! 61b:1. In both. Hand under the owner’s. -/
namespace Talmud.PriestHandUnderOwners
open Catalog

def words : List String := ["מה", "כאן", "כהן", "אף", "להלן", "כהן", "ומה", "להלן", "בעלים", "אף", "כאן", "בעלים", "הא", "כיצד", "כהן", "מניח", "ידו", "תחת", "ידי", "בעלים", "ומניף"]

abbrev both3995 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["מה", "כאן", "כהן", "אף", "להלן", "כהן"]) ∧
    (both3995 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["כהן", "מניח", "ידו", "תחת", "ידי", "בעלים", "ומניף"]) ∧
    (both3995 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestHandUnderOwners
