import VerifiedTalmud.Catalog
/-! 84a:8–9. Assume the old grain lacks freshness now and belongs to the end of the previous harvest. Test each cited reason separately. Vary the predicates independently to compare the reasons. No claim is made that all assignments occur in practice. -/
namespace Talmud.FreshnessAndTheFirstOfTheHarvest
open Catalog

def paragraph8 : List String := ["ולייתי", "מכרמל", "דאשתקד", "אמר", "קרא", "(ויקרא", "ב,", "יד)", "כרמל", "תקריב", "בעינא", "כרמל", "בשעת", "הקרבה", "וליכא"]
def paragraph9 : List String := ["איתמר", "רבי", "יוחנן", "אמר", "כרמל", "תקריב", "ר'", "אלעזר", "אומר", "ראשית", "קצירך", "ראשית", "קצירך", "ולא", "סוף", "קצירך"]

def words : List String := paragraph8 ++ paragraph9
abbrev freshRule (freshNow _firstCrop : Bool) := freshNow
abbrev firstRule (_freshNow firstCrop : Bool) := firstCrop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 21).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["ולייתי", "מכרמל", "דאשתקד"] ∧
     (words.drop 10).take 5 = ["בעינא", "כרמל", "בשעת", "הקרבה", "וליכא"]) ∧
    (freshRule false false = false ∧ firstRule false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 5 = ["רבי", "יוחנן", "אמר", "כרמל", "תקריב"] ∧
     (words.drop 22).take 9 = ["אלעזר", "אומר", "ראשית", "קצירך", "ראשית", "קצירך", "ולא", "סוף", "קצירך"]) ∧
    (freshRule f h = firstRule f h ↔ f = h) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.FreshnessAndTheFirstOfTheHarvest
