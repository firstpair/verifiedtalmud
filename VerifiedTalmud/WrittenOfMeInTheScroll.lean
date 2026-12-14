import VerifiedTalmud.Catalog
/-! 77a:7. David thought he had only now come and did not know that an old scroll already wrote of him. The word found is used of Lot’s daughters there and of David here; the hint needs both verses. -/
namespace Talmud.WrittenOfMeInTheScroll
open Catalog

def words : List String := ["דרש", "רבא", "מאי", "דכתיב", "(תהלים", "מ,", "ח)", "אז", "אמרתי", "הנה", "באתי", "במגילת", "ספר", "כתוב", "עלי", "אמר", "דוד", "אני", "אמרתי", "עתה", "באתי", "ולא", "ידעתי", "שבמגילת", "ספר", "כתוב", "עלי", "התם", "כתיב", "(בראשית", "יט,", "טו)", "הנמצאות", "הכא", "כתיב", "(תהלים", "פט,", "כא)", "מצאתי", "דוד", "עבדי", "בשמן", "קדשי", "משחתיו"]

abbrev surprised (thoughtNewlyCome writtenOfOld : Bool) := thoughtNewlyCome && writtenOfOld
abbrev linked2 (foundThere foundHere : Bool) := foundThere && foundHere

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דרש", "רבא"]) else
  if p = «king-david» then decide ((words.drop 15).take 2 = ["אמר", "דוד"]) else
  false

theorem textualCase (t w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 17).take 10 = ["אני", "אמרתי", "עתה", "באתי", "ולא", "ידעתי", "שבמגילת", "ספר", "כתוב", "עלי"]) ∧
    (surprised t w = true ↔ t = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 32).take 3 = ["הנמצאות", "הכא", "כתיב"]) ∧
    (linked2 a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WrittenOfMeInTheScroll
