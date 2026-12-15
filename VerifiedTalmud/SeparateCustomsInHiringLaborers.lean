import VerifiedTalmud.Catalog
/-! 83a:12. Hold the employer’s request for extra hours fixed. The first component tracks enforceability and the second tracks food. Vary just the custom concerning sweet provisions and compare the projected duties separately. -/
namespace Talmud.SeparateCustomsInHiringLaborers
open Catalog

def words : List String := ["מתני׳", "השוכר", "את", "הפועלים", "ואמר", "להם", "להשכים", "ולהעריב", "מקום", "שנהגו", "שלא", "להשכים", "ושלא", "להעריב", "אינו", "רשאי", "לכופן", "מקום", "שנהגו", "לזון", "יזון", "לספק", "במתיקה", "יספק", "הכל", "כמנהג", "המדינה"]

abbrev duties (hours food sweets : Bool) := (hours, food, sweets)

theorem textualCase (h f s : Bool) :
    ((words.drop 8).take 9 = ["מקום", "שנהגו", "שלא", "להשכים", "ושלא", "להעריב", "אינו", "רשאי", "לכופן"] ∧
     (words.drop 17).take 4 = ["מקום", "שנהגו", "לזון", "יזון"]) ∧
    ((duties h f s).1 = false ∧ (duties h f s).2.1 = true ↔ h = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> cases s <;> decide

theorem consequence (h f s : Bool) :
    ((words.drop 21).take 6 = ["לספק", "במתיקה", "יספק", "הכל", "כמנהג", "המדינה"]) ∧
    ((duties h f s).1 = (duties h f (!s)).1 ∧ (duties h f s).2.1 = (duties h f (!s)).2.1 ∧ duties h f s ≠ duties h f (!s)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> cases s <;> decide

end Talmud.SeparateCustomsInHiringLaborers
