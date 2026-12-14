import VerifiedTalmud.Catalog
/-! 92b:6–7. The inference is drawn for one who was impure or far away. The amora who draws it is named by abbreviation and is not linked. The same words appear for one who erred or was forced, who could not have acted. -/
namespace Talmud.DidNotOfferTheFirstPesach
open Catalog

def paragraph6 : List String := ["אמר", "ר\"נ", "מנא", "אמינא", "לה", "דתנן", "מי", "שהיה", "טמא", "או", "בדרך", "רחוקה", "ולא", "עשה", "את", "הראשון", "יעשה", "את", "השני", "מכלל", "דאי", "בעי", "עבד"]
def paragraph7 : List String := ["ורב", "ששת", "אמר", "לך", "אי", "הכי", "סיפא", "דקתני", "שגג", "או", "נאנס", "ולא", "עשה", "את", "הראשון", "יעשה", "את", "השני", "מדקתני", "ולא", "עשה", "מכלל", "דאי", "בעי", "עבד", "הרי", "שגג", "והרי", "נאנס"]

def words : List String := paragraph6 ++ paragraph7
abbrev couldAct (forcedOrErred : Bool) := !forcedOrErred
abbrev inferenceHolds (forcedOrErred : Bool) := couldAct forcedOrErred

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 23).take 4 = ["ורב", "ששת", "אמר", "לך"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 11 = ["ולא", "עשה", "את", "הראשון", "יעשה", "את", "השני", "מכלל", "דאי", "בעי", "עבד"]) ∧
    (inferenceHolds false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 48).take 4 = ["הרי", "שגג", "והרי", "נאנס"]) ∧
    (inferenceHolds f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DidNotOfferTheFirstPesach
