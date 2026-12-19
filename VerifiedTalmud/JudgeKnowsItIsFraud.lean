import VerifiedTalmud.Catalog
/-! 30b:15. The flag says whether he knows. I will decide by the witnesses. -/
namespace Talmud.JudgeKnowsItIsFraud
open Catalog

def words : List String := ["מנין", "לדיין", "שיודע", "בדין", "שהוא", "מרומה", "שלא", "יאמר", "הואיל", "והעדים", "מעידין", "אחתכנו", "ויהא"]

abbrev rule3722 (knowsFraud : Bool) : Bool := !knowsFraud

theorem textualCase  :
    ((words.drop 0).take 6 = ["מנין", "לדיין", "שיודע", "בדין", "שהוא", "מרומה"]) ∧
    (rule3722 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["שלא", "יאמר", "הואיל", "והעדים", "מעידין", "אחתכנו"]) ∧
    (rule3722 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgeKnowsItIsFraud
