import VerifiedTalmud.Catalog
import VerifiedTalmud.AnOralDivisionOfProperty
/-! 14b:16. Apply the next mishna’s formalization to the proposed reading of deliver. Rabbi Elazar is indexed as in 14b:17. The two sets of methods agree in the healthy case. For either class of property compare membership of speech in the methods of the Rabbis and Rabbi Elazar. This tests one suggested explanation. -/
namespace Talmud.DeliveryAndTheDeathbedAlternative
open Catalog

def words : List String := ["לא", "בבריא", "דכולי", "עלמא", "לא", "פליגי", "והכא", "במאי", "עסקינן", "בשכיב", "מרע", "ובפלוגתא", "דר'", "אלעזר", "ורבנן", "קמיפלגי"]

abbrev methods1654 := Talmud.AnOralDivisionOfProperty.methods

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 12).take 2 = ["דר'", "אלעזר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 6 = ["לא", "בבריא", "דכולי", "עלמא", "לא", "פליגי"]) ∧
    (methods1654 true false l = methods1654 false false l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 9).take 7 = ["בשכיב", "מרע", "ובפלוגתא", "דר'", "אלעזר", "ורבנן", "קמיפלגי"]) ∧
    ((Talmud.AnOralDivisionOfProperty.Method.speech ∈ methods1654 true d l ∧ Talmud.AnOralDivisionOfProperty.Method.speech ∉ methods1654 false d l) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.DeliveryAndTheDeathbedAlternative
