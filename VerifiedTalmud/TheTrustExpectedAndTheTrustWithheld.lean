import VerifiedTalmud.Catalog
/-! 6b:4. Separate the expectation of trust from the reported lack of trust. The same object of trust occurs twice. Hold actual trust absent. The assessment still requires a premise about what was expected. -/
namespace Talmud.TheTrustExpectedAndTheTrustWithheld
open Catalog

def words : List String := ["יבטח", "בשם", "ה'", "מאי", "טעמא", "משום", "דהוה", "ליה", "לבטוח", "בשם", "ה'", "ולא", "בטח:"]

abbrev failure77 (expected actual : Bool) := expected && !actual

theorem textualCase  :
    ((words.drop 0).take 3 = ["יבטח", "בשם", "ה'"] ∧
     (words.drop 5).take 8 = ["משום", "דהוה", "ליה", "לבטוח", "בשם", "ה'", "ולא", "בטח:"]) ∧
    (failure77 true false = true ∧ words.count "בשם" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 6).take 7 = ["דהוה", "ליה", "לבטוח", "בשם", "ה'", "ולא", "בטח:"]) ∧
    (failure77 e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheTrustExpectedAndTheTrustWithheld
