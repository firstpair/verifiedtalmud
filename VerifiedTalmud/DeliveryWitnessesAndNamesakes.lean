import VerifiedTalmud.Catalog
/-! 24b:13–14. The first coordinate tracks identification in the two-men case, the second in the two-wives case. Elazar’s explanation uses witnesses to delivery. The parallel uses the same independent evidence. The model does not treat the shared name on the document as identifying the recipient. -/
namespace Talmud.DeliveryWitnessesAndNamesakes
open Catalog

def paragraph13 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "בעדי", "מסירה", "ור'", "אלעזר", "היא"]
def paragraph14 : List String := ["הכא", "נמי", "בעדי", "מסירה", "ור'", "אלעזר", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev distinguished (twoWives witnesses : Bool) := if twoWives then (false,witnesses) else (witnesses,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 7).take 2 = ["ור'", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 5).take 5 = ["בעדי", "מסירה", "ור'", "אלעזר", "היא"]) ∧
    ((distinguished false w).1 = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 10).take 7 = ["הכא", "נמי", "בעדי", "מסירה", "ור'", "אלעזר", "היא"]) ∧
    ((distinguished true w).2 = (distinguished false w).1 ∧ distinguished true false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DeliveryWitnessesAndNamesakes
