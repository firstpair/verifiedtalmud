import VerifiedTalmud.Catalog
/-! 74a:8–9. The first flag marks a tanna who counts permission through the mother’s slaughter, the second slaughter of the animal itself. The baraita says the eight-month fetus is of a kind that has slaughter, yet its own slaughter does not purify it. The tanna of the mishna does not count slaughter through the mother, so for him the fetus’s kind has slaughter only if it is slaughtered itself. Plain Rav Kahana is left unnamed by the project’s convention. -/
namespace Talmud.EightMonthFetusAndItsKind
open Catalog

def paragraph8 : List String := ["בן", "שמנה", "חי", "[וכו']:", "והתניא", "בן", "שמנה", "חי", "יוכיח", "שאף", "על", "פי", "שיש", "במינו", "שחיטה", "אין", "שחיטתו", "מטהרתו"]
def paragraph9 : List String := ["אמר", "רב", "כהנא", "יש", "במינו", "שחיטה", "אגב", "אמו", "ותנא", "דידן", "מינא", "דאמיה", "לא", "פריך"]

def words : List String := paragraph8 ++ paragraph9
abbrev kindHasSlaughter (viaMotherCounts direct : Bool) : Bool := direct || viaMotherCounts

theorem textualCase (d : Bool) :
    ((words.drop 15).take 3 = ["אין", "שחיטתו", "מטהרתו"]) ∧
    (kindHasSlaughter true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 28).take 4 = ["מינא", "דאמיה", "לא", "פריך"]) ∧
    (kindHasSlaughter false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EightMonthFetusAndItsKind
