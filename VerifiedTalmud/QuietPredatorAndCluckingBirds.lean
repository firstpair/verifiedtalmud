import VerifiedTalmud.Catalog
/-! 53b:1. Compare the noisy predator at the end of 53a with the quiet one here. The first view infers action. The second treats fear alone as an adequate explanation for the sound. -/
namespace Talmud.QuietPredatorAndCluckingBirds
open Catalog

def words : List String := ["אהדדי", "כי", "פליגי", "דאיהו", "קא", "שתיק", "ואינהו", "קמקרקרן", "מר", "סבר", "מעשה", "קא", "עביד", "בהו", "ומר", "סבר", "מחמת", "בעתותיה", "הוא", "דקא", "עבדן"]

abbrev suspect579 (actionReading quiet clucking : Bool) := actionReading && quiet && clucking

theorem textualCase (q : Bool) :
    ((words.drop 1).take 7 = ["כי", "פליגי", "דאיהו", "קא", "שתיק", "ואינהו", "קמקרקרן"]) ∧
    (suspect579 true q true ≠ suspect579 false q true ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (a : Bool) :
    ((words.drop 8).take 13 = ["מר", "סבר", "מעשה", "קא", "עביד", "בהו", "ומר", "סבר", "מחמת", "בעתותיה", "הוא", "דקא", "עבדן"]) ∧
    (suspect579 a true true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.QuietPredatorAndCluckingBirds
