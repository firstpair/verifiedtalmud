import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:5. In Yohanan’s report both sanction and explicit prohibition carry over to eating sacred food in impurity. Compare both components with a rule that suppresses the warning. -/
namespace Talmud.BardelasTwoImpurityClauses
open Catalog

def words : List String := ["רבי", "יוחנן", "אמר", "תני", "ברדלא", "אתיא", "טומאתו", "טומאתו", "מביאת", "מקדש", "מה", "להלן", "ענש", "והזהיר", "אף", "כאן", "ענש", "והזהיר"]

abbrev transferBoth (penalty warning : Bool) := (penalty,warning)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  if p = «bardela-impurity» then decide ((words.drop 4).take 1 = ["ברדלא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bardela-impurity» = true ∧
     (words.drop 0).take 10 = ["רבי", "יוחנן", "אמר", "תני", "ברדלא", "אתיא", "טומאתו", "טומאתו", "מביאת", "מקדש"] ∧
     (words.drop 10).take 8 = ["מה", "להלן", "ענש", "והזהיר", "אף", "כאן", "ענש", "והזהיר"]) ∧
    (transferBoth true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bardela-impurity» = true ∧
     (words.drop 10).take 8 = ["מה", "להלן", "ענש", "והזהיר", "אף", "כאן", "ענש", "והזהיר"]) ∧
    (transferBoth p w ≠ (p,false) ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.BardelasTwoImpurityClauses
