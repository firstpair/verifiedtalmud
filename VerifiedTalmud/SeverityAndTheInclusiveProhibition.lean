import VerifiedTalmud.Catalog
/-! 101a:13. Model the two proposed grounds for a second prohibition to take effect as alternatives in the objection. Use the passage’s comparison of severity with food impurity. This is the challenger’s premise, leaving any later answer open. -/
namespace Talmud.SeverityAndTheInclusiveProhibition
open Catalog

def words : List String := ["ורבי", "יוסי", "הגלילי", "נהי", "דאיסור", "כולל", "לית", "ליה", "באיסור", "קל", "יבא", "איסור", "חמור", "יחול", "על", "איסור", "קל", "ומאי", "ניהו", "טומאת", "הגוף", "שהרי", "טומאת", "הגוף", "בכרת"]

abbrev argument (acceptsInclusive broader moreSevere : Bool) := (acceptsInclusive && broader) || moreSevere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 8 = ["ורבי", "יוסי", "הגלילי", "נהי", "דאיסור", "כולל", "לית", "ליה"] ∧
     (words.drop 10).take 7 = ["יבא", "איסור", "חמור", "יחול", "על", "איסור", "קל"]) ∧
    (argument false b s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 17).take 8 = ["ומאי", "ניהו", "טומאת", "הגוף", "שהרי", "טומאת", "הגוף", "בכרת"]) ∧
    (argument false b true ≠ argument false b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SeverityAndTheInclusiveProhibition
