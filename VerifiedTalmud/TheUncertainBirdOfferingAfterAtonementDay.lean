import VerifiedTalmud.Catalog
/-! 25a:16. Model an outstanding requirement that enables eating sacrificial food separately from one assumed discharged by the day. The passage supplies the enabling case. The contrasting discharge is hypothetical. Dependence on the date appears only if the enabling function is absent. -/
namespace Talmud.TheUncertainBirdOfferingAfterAtonementDay
open Catalog

def words : List String := ["האשה", "שיש", "עליה", "חטאת", "העוף", "ספק", "ועבר", "עליה", "יוה\"כ", "חייבת", "להביא", "לאחר", "יום", "הכיפורים", "מפני", "שהיא", "מכשרת", "לאכול", "בזבחים", "חטאת", "העוף", "הבאה", "על", "הספק", "אם", "משנמלקה", "נודע", "תקבר:"]

abbrev outstanding106 (due enables dayPassed : Bool) := due && (enables || !dayPassed)

theorem textualCase (d : Bool) :
    ((words.drop 6).take 8 = ["ועבר", "עליה", "יוה\"כ", "חייבת", "להביא", "לאחר", "יום", "הכיפורים"] ∧
     (words.drop 14).take 5 = ["מפני", "שהיא", "מכשרת", "לאכול", "בזבחים"]) ∧
    (outstanding106 true true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    ((words.drop 3).take 3 = ["חטאת", "העוף", "ספק"] ∧
     (words.drop 14).take 5 = ["מפני", "שהיא", "מכשרת", "לאכול", "בזבחים"]) ∧
    (outstanding106 true e false ≠ outstanding106 true e true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheUncertainBirdOfferingAfterAtonementDay
