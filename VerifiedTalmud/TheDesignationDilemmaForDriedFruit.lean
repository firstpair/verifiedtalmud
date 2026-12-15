import VerifiedTalmud.Catalog
/-! 26b:17–18. Take Rav Kahana’s case of drying before Shabbat without the owner’s knowledge. Leave the numbered Kahana identity open. For fruit that lost and regained fitness, test the two challenges. Each assumes an outcome independent of designation. Leave the dispute open. -/
namespace Talmud.TheDesignationDilemmaForDriedFruit
open Catalog

def paragraph17 : List String := ["וכי", "תימא", "דלא", "ידע", "אי", "חזו", "אי", "לא", "חזו", "והאמר", "רב", "כהנא", "מוקצה", "שיבש", "ואין", "הבעלים", "מכירין", "בו", "מותר"]
def paragraph18 : List String := ["אלא", "לאו", "דחזו", "ואדחו", "והדר", "אחזו", "ואי", "אמרת", "אין", "מוקצה", "למה", "להו", "הזמנה", "אלא", "מאי", "יש", "מוקצה", "כי", "אזמין", "להו", "מאי", "הוי"]

def words : List String := paragraph17 ++ paragraph18
abbrev meaningful (without withPrior : Bool) := !without && withPrior

theorem textualCase  :
    ((words.drop 9).take 10 = ["והאמר", "רב", "כהנא", "מוקצה", "שיבש", "ואין", "הבעלים", "מכירין", "בו", "מותר"]) ∧
    (∀ d : Bool, meaningful true d = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 25).take 7 = ["ואי", "אמרת", "אין", "מוקצה", "למה", "להו", "הזמנה"] ∧
     (words.drop 32).take 9 = ["אלא", "מאי", "יש", "מוקצה", "כי", "אזמין", "להו", "מאי", "הוי"]) ∧
    (meaningful p p = false ∧ meaningful false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheDesignationDilemmaForDriedFruit
