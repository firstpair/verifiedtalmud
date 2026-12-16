import VerifiedTalmud.Catalog
/-! 46b:20. Treat waiver as belonging to the person honored. If the family wants the eulogy and the deceased declined it, only the living-honor branch retains it. Assume the deceased did not waive and collection follows an outstanding duty. The heirs can decline their own honor alone. -/
namespace Talmud.WhoMayWaiveTheEulogy
open Catalog

def words : List String := ["איבעיא", "להו", "הספידא", "יקרא", "דחיי", "הוי", "או", "יקרא", "דשכבי", "הוי", "למאי", "נפקא", "מינה", "דאמר", "לא", "תספדוה", "לההוא", "גברא", "אי", "נמי", "לאפוקי", "מיורשין"]

abbrev required137 (deadHonor deceasedWaives familyWaives : Bool) := if deadHonor then !deceasedWaives else !familyWaives

theorem textualCase (d : Bool) :
    ((words.drop 2).take 8 = ["הספידא", "יקרא", "דחיי", "הוי", "או", "יקרא", "דשכבי", "הוי"] ∧
     (words.drop 14).take 4 = ["לא", "תספדוה", "לההוא", "גברא"]) ∧
    (required137 d true false = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 18).take 4 = ["אי", "נמי", "לאפוקי", "מיורשין"]) ∧
    (required137 d false true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhoMayWaiveTheEulogy
