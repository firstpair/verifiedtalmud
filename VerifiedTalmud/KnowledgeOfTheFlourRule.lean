import VerifiedTalmud.Catalog
/-! 46b:6. Distinguish knowing that ḥalla is not separated from flour from believing the wrong reason for that rule. Someone who attributes it only to the priest’s labor may think that waiving the labor suffices. In the model of the priest’s reasoning, a waiver changes the conclusion only when the general rule is known and labor is taken as the entire reason. No waiver validates the separation here. -/
namespace Talmud.KnowledgeOfTheFlourRule
open Catalog

def words : List String := ["והאמרת", "אדם", "יודע", "שאין", "מפרישים", "חלה", "קמח", "יודע", "ואינו", "יודע", "יודע", "שאין", "מפריש", "חלה", "קמח", "ואינו", "יודע", "דסבר", "טעמייהו", "מאי", "משום", "טירחא", "דכהן", "וטירחא", "דכהן", "אחילתיה"]

def assumesValid (knowsRule laborOnly waived : Bool) := !knowsRule || (laborOnly && waived)

theorem textualCase (labor waived : Bool) :
    ((words.drop 7).take 3 = ["יודע", "ואינו", "יודע"]) ∧
    (assumesValid true labor waived = true ↔ labor = true ∧ waived = true) := by
  refine ⟨by decide, ?_⟩
  cases labor <;> cases waived <;> decide

theorem consequence (knows labor : Bool) :
    ((words.drop 23).take 3 = ["וטירחא", "דכהן", "אחילתיה"]) ∧
    (assumesValid knows labor true ≠ assumesValid knows labor false ↔ knows = true ∧ labor = true) := by
  refine ⟨by decide, ?_⟩
  cases knows <;> cases labor <;> decide

end Talmud.KnowledgeOfTheFlourRule
