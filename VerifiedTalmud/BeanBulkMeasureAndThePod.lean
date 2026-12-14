import VerifiedTalmud.Catalog
/-! 119a:13–15. The first flag selects Rabbi Hanina’s view, the second the stated bean-bulk. Rabbi Yohanan holds it is no measure, only a reply in kind to the first tanna. The identification of Rabbi Hanina with Rabbi Hanina bar Hama is assumed. The first flag marks a bean pod, the second the wish to handle the seeds by it. He rules the bean pod pure and the pod of small legumes impure, because one wants to handle those by it. -/
namespace Talmud.BeanBulkMeasureAndThePod
open Catalog

def paragraph13 : List String := ["איתמר", "רבי", "חנינא", "אמר", "זהו", "שיעור", "ור'", "יוחנן", "אמר", "אין", "זה", "שיעור"]
def paragraph14 : List String := ["אין", "זה", "שיעור", "והא", "קתני", "כפול", "איידי", "דקאמר", "ת\"ק", "שיעורא", "קאמרי", "אינהו", "נמי", "שיעורא"]
def paragraph15 : List String := ["ת\"ש", "רבי", "אלעזר", "בן", "עזריה", "מטהר", "בשל", "פול", "ומטמא", "בשל", "קטנית", "מפני", "שרוצה", "במשמישן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev fixedMeasure (haninaView stated : Bool) := haninaView && stated
abbrev podSusceptible (isBean wantsHandling : Bool) := !isBean && wantsHandling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 1 = ["חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 28).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 5 = ["רבי", "חנינא", "אמר", "זהו", "שיעור"]) ∧
    (fixedMeasure true true = true ∧ fixedMeasure false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 31).take 6 = ["מטהר", "בשל", "פול", "ומטמא", "בשל", "קטנית"]) ∧
    (podSusceptible true w = false ∧ podSusceptible false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BeanBulkMeasureAndThePod
