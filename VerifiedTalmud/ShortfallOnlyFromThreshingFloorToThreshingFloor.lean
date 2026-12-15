import VerifiedTalmud.Catalog
/-! 40a:14. A tanna taught before Rav Naḥman; flags: the owner measured from his threshing floor, the bailee returned from his threshing floor. Measures in the house exceed those of the threshing floor, so a return from the house gets no deduction for shortfall. -/
namespace Talmud.ShortfallOnlyFromThreshingFloorToThreshingFloor
open Catalog

def words : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "בד\"א", "שמדד", "לו", "מתוך", "גורנו", "והחזיר", "לו", "מתוך", "גורנו", "אבל", "מדד", "לו", "מתוך", "גורנו", "והחזיר", "לו", "מתוך", "ביתו", "אינו", "יוציא", "לו", "חסרונות", "מפני", "שמותירות"]

abbrev deducts (measuredFromFloor returnedFromFloor : Bool) : Bool := measuredFromFloor && returnedFromFloor

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 8 = ["שמדד", "לו", "מתוך", "גורנו", "והחזיר", "לו", "מתוך", "גורנו"]) ∧
    (deducts true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 19).take 10 = ["והחזיר", "לו", "מתוך", "ביתו", "אינו", "יוציא", "לו", "חסרונות", "מפני", "שמותירות"]) ∧
    (deducts true false = false ∧ deducts true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShortfallOnlyFromThreshingFloorToThreshingFloor
