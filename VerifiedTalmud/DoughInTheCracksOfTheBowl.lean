import VerifiedTalmud.Catalog
/-! 45b:1. In the second baraita begun on 45a the same test governs interposition and the violation for possession. The size flag records at least an olive-bulk. Only dough below the threshold that reinforces the bowl escapes both consequences in this version. -/
namespace Talmud.DoughInTheCracksOfTheBowl
open Catalog

def words : List String := ["אינו", "חוצץ", "ואינו", "עובר", "במקום", "שאין", "עשוי", "לחזק", "חוצץ", "ועובר", "במה", "דברים", "אמורים", "בפחות", "מכזית", "אבל", "בכזית", "אפילו", "במקום", "העשוי", "לחזק", "חוצץ", "ועובר"]

abbrev counts778 (olive reinforces : Bool) := olive || !reinforces

theorem textualCase (q : Bool) :
    ((words.drop 0).take 10 = ["אינו", "חוצץ", "ואינו", "עובר", "במקום", "שאין", "עשוי", "לחזק", "חוצץ", "ועובר"]) ∧
    (counts778 q true ≠ counts778 q false ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q r : Bool) :
    ((words.drop 10).take 13 = ["במה", "דברים", "אמורים", "בפחות", "מכזית", "אבל", "בכזית", "אפילו", "במקום", "העשוי", "לחזק", "חוצץ", "ועובר"]) ∧
    (counts778 q r = false ↔ q = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases r <;> decide

end Talmud.DoughInTheCracksOfTheBowl
