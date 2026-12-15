import VerifiedTalmud.Catalog
/-! 43a:19. Read each even as extending the prior range of the fragrant trees blessing. The numbered namesakes of Adda bar Ahava and Kahana are unresolved. The final inclusion adds oil containing ground spices to the two preparations already accepted. -/
namespace Talmud.CostusAndTwoKindsOfScentedOil
open Catalog

def words : List String := ["אמר", "ר'", "אדא", "בר", "אהבה", "האי", "כשרתא", "מברכין", "עלויה", "בורא", "עצי", "בשמים", "אבל", "משחא", "כבישא", "לא", "ורב", "כהנא", "אמר", "אפילו", "משחא", "כבישא", "אבל", "משחא", "טחינא", "לא", "נהרדעי", "אמרי", "אפי'", "משחא", "טחינא"]

inductive Preparation where | costus | pressed | ground deriving DecidableEq
abbrev adda (p : Preparation) := p == .costus
abbrev kahana (p : Preparation) := p != .ground
abbrev nehardea (_p : Preparation) := true

theorem textualCase (p : Preparation) :
    ((words.drop 5).take 11 = ["האי", "כשרתא", "מברכין", "עלויה", "בורא", "עצי", "בשמים", "אבל", "משחא", "כבישא", "לא"] ∧
     (words.drop 19).take 7 = ["אפילו", "משחא", "כבישא", "אבל", "משחא", "טחינא", "לא"]) ∧
    (adda p ≠ kahana p ↔ p = .pressed) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Preparation) :
    ((words.drop 26).take 5 = ["נהרדעי", "אמרי", "אפי'", "משחא", "טחינא"]) ∧
    (nehardea p ≠ kahana p ↔ p = .ground) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CostusAndTwoKindsOfScentedOil
