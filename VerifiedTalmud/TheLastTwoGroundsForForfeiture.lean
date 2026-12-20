import VerifiedTalmud.Catalog
import VerifiedTalmud.TheWarningAndResponsibilityForOthers
/-! 29b:1. After the two grounds on 29a, reuse the condition on failure to protest in Shevuot. In the last pair, test omissions against prior ability and a public pledge respectively. Hold the earlier two financial cases absent. Completing a public pledge clears the pair exactly when there is no remaining failure to protest. -/
namespace Talmud.TheLastTwoGroundsForForfeiture
open Catalog

def words : List String := ["ועל", "שהיה", "ספק", "בידם", "למחות", "ולא", "מיחו", "ועל", "שפוסקים", "צדקה", "ברבים", "ואינן", "נותנין"]
def context29ap15 : List String := ["ובשביל", "ד'", "דברים", "נכסי", "בעלי", "בתים", "נמסרין", "למלכות", "על", "משהי", "שטרות", "פרועים", "ועל", "מלוי", "ברבית"]


open TheWarningAndResponsibilityForOthers
def laterGrounds (able protested promised paid : Bool) :=
  shared able protested || (promised && !paid)

theorem protestAndPledge (a p : Bool) :
    ((context29ap15.drop 3).take 5 = ["נכסי", "בעלי", "בתים", "נמסרין", "למלכות"] ∧
     (context29ap15.drop 8).take 7 = ["על", "משהי", "שטרות", "פרועים", "ועל", "מלוי", "ברבית"] ∧
     (words.drop 0).take 7 = ["ועל", "שהיה", "ספק", "בידם", "למחות", "ולא", "מיחו"]) ∧
    (laterGrounds a false p false = (a || p) ∧ laterGrounds false p false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem outstandingGift (a p : Bool) :
    ((words.drop 7).take 6 = ["ועל", "שפוסקים", "צדקה", "ברבים", "ואינן", "נותנין"]) ∧
    (laterGrounds a p true false ≠ laterGrounds a p true true ↔ a = false ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.TheLastTwoGroundsForForfeiture
