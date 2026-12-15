import VerifiedTalmud.Catalog
/-! 139b:6–7. Fix existing stock and compare dates with barley. The baraita describes drinking from the new batch during the festival. Compare an unobvious pretext with an evident one while varying the claimed festival use. Apply only the distinction given in the reply. -/
namespace Talmud.NewBeerAndAnEvidentPretext
open Catalog

def paragraph6 : List String := ["מאי", "שנא", "מהא", "דתניא", "מטילין", "שכר", "במועד", "לצורך", "המועד", "שלא", "לצורך", "המועד", "אסור", "אחד", "שכר", "תמרים", "ואחד", "שכר", "שעורים", "אע\"פ", "שיש", "להן", "ישן", "מערים", "ושותה", "מן", "החדש"]
def paragraph7 : List String := ["התם", "לא", "מוכחא", "מילתא", "הכא", "מוכחא", "מילתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev festivalUse (drinksNew evident : Bool) := drinksNew && !evident
abbrev accepted (_dates old drinksNew : Bool) := !old || festivalUse drinksNew false

theorem textualCase (d : Bool) :
    ((words.drop 7).take 6 = ["לצורך", "המועד", "שלא", "לצורך", "המועד", "אסור"] ∧
     (words.drop 13).take 14 = ["אחד", "שכר", "תמרים", "ואחד", "שכר", "שעורים", "אע\"פ", "שיש", "להן", "ישן", "מערים", "ושותה", "מן", "החדש"]) ∧
    (accepted true true d = accepted false true d ∧ accepted true true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 27).take 7 = ["התם", "לא", "מוכחא", "מילתא", "הכא", "מוכחא", "מילתא"]) ∧
    (festivalUse d false ≠ festivalUse d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NewBeerAndAnEvidentPretext
