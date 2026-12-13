import VerifiedTalmud.Catalog
/-! 85a:5. Model this particular inference by the absence of witnesses and availability of a denial. The witness variable matters only when denial is available. Absence of witnesses alone does not ensure the inference in the model. With that absence fixed, failure is equivalent to denial being unavailable. -/
namespace Talmud.AbahuAndTheAlternativePlea
open Catalog

def words : List String := ["אתא", "לקמיה", "דרבי", "אבהו", "א\"ל", "אית", "לך", "סהדי", "דפרעתינהו", "אמר", "ליה", "לא", "אמר", "ליה", "מיגו", "דיכולין", "לומר", "לא", "היו", "דברים", "מעולם", "יכולין", "נמי", "למימר", "סיטראי", "נינהו"]

def argument (witnesses canDeny : Bool) := !witnesses && canDeny

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["דרבי", "אבהו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 4 = ["אית", "לך", "סהדי", "דפרעתינהו"] ∧
     (words.drop 9).take 3 = ["אמר", "ליה", "לא"] ∧
     (words.drop 14).take 7 = ["מיגו", "דיכולין", "לומר", "לא", "היו", "דברים", "מעולם"]) ∧
    (argument false d ≠ argument true d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 21).take 5 = ["יכולין", "נמי", "למימר", "סיטראי", "נינהו"]) ∧
    (argument false d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AbahuAndTheAlternativePlea
