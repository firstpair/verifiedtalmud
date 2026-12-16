import VerifiedTalmud.Catalog
/-! 89b:6–8. Smaller positions mean earlier service. Place the limbs first, then the two blood rites, then the portions of the sin offering. The second ordering reverses the disputed pair while retaining both explicit priorities. Together the two examples witness why neither inference is forced. -/
namespace Talmud.CrossedPrioritiesInTheOfferingQuestion
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "דם", "חטאת", "ואיברי", "עולה", "איזה", "מהן", "קודם", "דם", "חטאת", "קודם", "מפני", "שמרצה", "או", "דילמא", "איברי", "עולה", "קודמין", "מפני", "שהן", "כליל", "לאישים"]
def paragraph7 : List String := ["ת\"ש", "דם", "חטאת", "קודם", "לדם", "עולה", "לדם", "עולה", "הוא", "דקדים", "לאיברי", "עולה", "לא", "קדים"]
def paragraph8 : List String := ["אדרבה", "מסיפא", "איברי", "עולה", "קודמין", "לאימורי", "חטאת", "לאימורי", "חטאת", "הוא", "דקדים", "לדם", "חטאת", "לא", "קדים", "אלא", "מהא", "ליכא", "למשמע", "מינה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev precedents127 (sinBlood burntBlood limbs portions : Nat) := sinBlood < burntBlood ∧ limbs < portions

theorem textualCase  :
    ((words.drop 2).take 7 = ["דם", "חטאת", "ואיברי", "עולה", "איזה", "מהן", "קודם"] ∧
     (words.drop 24).take 5 = ["דם", "חטאת", "קודם", "לדם", "עולה"]) ∧
    (precedents127 1 2 0 3 ∧ 0 < 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 5 = ["איברי", "עולה", "קודמין", "לאימורי", "חטאת"] ∧
     (words.drop 52).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (precedents127 0 2 1 3 ∧ precedents127 1 2 0 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrossedPrioritiesInTheOfferingQuestion
