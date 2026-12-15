import VerifiedTalmud.Catalog
/-! 5a:22. The first flag marks incense rather than oil, the second half the quantity. For the oil, Rava reads “like it”: only the full formula is forbidden, half is permitted. Incense is offered half in the morning and half in the afternoon, so every preparation of it is forbidden, half or whole. -/
namespace Talmud.HalfTheOilHalfTheIncense
open Catalog

def words : List String := ["אמר", "לך", "רבא", "גבי", "שמן", "כתיב", "ובמתכונתו", "לא", "תעשו", "כמוהו", "כמוהו", "הוא", "דאסור", "אבל", "חציו", "שפיר", "דמי", "גבי", "קטרת", "דכתיב", "והקטרת", "אשר", "תעשה", "כל", "עשייה", "דקטרת", "אפשר", "דמקטיר", "פרס", "שחרית", "ופרס", "בין", "הערבים"]

abbrev forbiddenToMake (isIncense half : Bool) : Bool := !half || isIncense

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["כמוהו", "הוא", "דאסור", "אבל", "חציו", "שפיר", "דמי"]) ∧
    (forbiddenToMake false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 6 = ["דמקטיר", "פרס", "שחרית", "ופרס", "בין", "הערבים"]) ∧
    (forbiddenToMake true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HalfTheOilHalfTheIncense
