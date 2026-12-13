import VerifiedTalmud.Catalog
/-! 42a:6-7. The dilemma Abaye puts to Rabba concerns the classification of an adjudicated fine. Other conditions for the oath offering are assumed. -/
namespace Talmud.AfterJudgmentOath
open Catalog

def money (judgment converts : Bool) := judgment && converts
def answer (p : Person) (judgment : Bool) := money judgment (decide (p = «rabbah-b-nachmani»))

theorem differ (j : Bool) :
    answer «rabbah-b-nachmani» j ≠ money j false ↔ j = true := by cases j <;> decide

theorem result  :
    answer «rabbah-b-nachmani» true = true ∧ answer «rabbah-b-nachmani» false = false := by decide

end Talmud.AfterJudgmentOath
