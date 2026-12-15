import VerifiedTalmud.Catalog
/-! 44b:14–15. Hold the widow case narrower and vary whether it supplies the stated lineage defect. Treat comparable personal disqualification as the answer to this specific objection, without deriving other lineage rules. -/
namespace Talmud.LineageInferenceFromTheWidow
open Catalog

def paragraph14 : List String := ["מק\"ו", "מאלמנה", "ומה", "אלמנה", "לכ\"ג", "שאין", "איסורה", "שוה", "בכל", "בנה", "פגום", "זו", "שאיסורה", "שוה", "בכל", "אינו", "דין", "שבנה", "פגום"]
def paragraph15 : List String := ["וכ\"ת", "מה", "לאלמנה", "שכן", "היא", "עצמה", "מתחללת", "הכא", "נמי", "כיון", "שבעלה", "עשאה", "זונה"]

def words : List String := paragraph14 ++ paragraph15
abbrev scopeArgument (general sourceDefect : Bool) := general && sourceDefect
abbrev survivesChallenge (general sourceDefect comparable : Bool) := scopeArgument general sourceDefect && comparable

theorem textualCase (d : Bool) :
    ((words.drop 5).take 6 = ["שאין", "איסורה", "שוה", "בכל", "בנה", "פגום"] ∧
     (words.drop 11).take 8 = ["זו", "שאיסורה", "שוה", "בכל", "אינו", "דין", "שבנה", "פגום"]) ∧
    (scopeArgument true d = d ∧ scopeArgument false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    ((words.drop 20).take 6 = ["מה", "לאלמנה", "שכן", "היא", "עצמה", "מתחללת"] ∧
     (words.drop 26).take 6 = ["הכא", "נמי", "כיון", "שבעלה", "עשאה", "זונה"]) ∧
    (survivesChallenge true true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LineageInferenceFromTheWidow
