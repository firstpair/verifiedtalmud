import VerifiedTalmud.Catalog
/-! 9a:11. Fix consecration before sprinkling. Readiness here means that the loaves have formed the crust required for slaughter. After consecration let sprinkling mark eligibility for the three listed liabilities, leaving their individual triggers implicit. -/
namespace Talmud.TwoLoavesAfterTheLambsBlood
open Catalog

def words : List String := ["שתי", "הלחם", "מועלין", "בהן", "משהוקדשו", "קרמו", "בתנור", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "(ובלינה)", "ולישחוט", "עליהן", "את", "הזבח", "נזרק", "דמן", "של", "כבשים", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "ואין", "בהן", "מעילה"]

abbrev misuse (consecrated sprinkled : Bool) := consecrated && !sprinkled
abbrev ready (crust sprinkled : Bool) := crust && !sprinkled

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["שתי", "הלחם", "מועלין", "בהן", "משהוקדשו"] ∧
     (words.drop 5).take 2 = ["קרמו", "בתנור"]) ∧
    ((misuse true false && ready c false) = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 18).take 13 = ["נזרק", "דמן", "של", "כבשים", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "ואין", "בהן", "מעילה"]) ∧
    (misuse true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoLoavesAfterTheLambsBlood
