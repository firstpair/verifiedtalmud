import VerifiedTalmud.Catalog
/-! 26a:10–11. The third flag marks the view that the signing witnesses effect the divorce. The names in these paragraphs are abbreviated and are not linked. A signed bill is valid whether or not delivery was witnessed, and an unsigned one is not. -/
namespace Talmud.SigningOrDeliveryWitnesses
open Catalog

def paragraph10 : List String := ["דאי", "אשמעינן", "הך", "קמייתא", "בההיא", "הוא", "דאיכא", "לאוקמה", "כר\"א", "דקתני", "אין", "כותבין", "וקתני", "כתבו"]
def paragraph11 : List String := ["אבל", "סיפא", "דקתני", "שאין", "קיום", "הגט", "אלא", "בחותמיו", "אימא", "ר\"מ", "היא", "דאמר", "עדי", "חתימה", "כרתי"]

def words : List String := paragraph10 ++ paragraph11
abbrev valid (signed delivered signingEffects : Bool) := if signingEffects then signed else delivered

theorem textualCase  :
    ((words.drop 9).take 5 = ["דקתני", "אין", "כותבין", "וקתני", "כתבו"]) ∧
    (valid false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 25).take 4 = ["דאמר", "עדי", "חתימה", "כרתי"]) ∧
    (valid false true true = false ∧ valid true d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SigningOrDeliveryWitnesses
