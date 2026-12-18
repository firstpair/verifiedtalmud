import VerifiedTalmud.Catalog
/-! 108b:1. The flag says whether he is ashamed. Yes, shame is a benefit. -/
namespace Talmud.BenefitOfBeingAshamed
open Catalog

def words : List String := ["כיסופא", "מי", "לית", "ליה", "התם", "נמי", "אית", "ליה", "הנאה", "בההיא", "הנאה", "דמיכסיף", "מיניה:"]

abbrev benefit3090 (ashamed : Bool) : Bool := ashamed

theorem textualCase  :
    ((words.drop 0).take 4 = ["כיסופא", "מי", "לית", "ליה"]) ∧
    (benefit3090 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 9 = ["התם", "נמי", "אית", "ליה", "הנאה", "בההיא", "הנאה", "דמיכסיף", "מיניה:"]) ∧
    (benefit3090 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenefitOfBeingAshamed
