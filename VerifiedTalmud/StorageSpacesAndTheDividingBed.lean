import VerifiedTalmud.Catalog
/-! 8a:6. Count the upper and lower recesses separately. The last two cases concern storage of wine and oil in the baraita as quoted. The case combines a dividing bed with clearance beneath it. This tests the scope of the example. The abbreviation does not distinguish the two namesakes. -/
namespace Talmud.StorageSpacesAndTheDividingBed
open Catalog

def words : List String := ["כל", "מקום", "שאין", "מכניסין", "כו':", "כל", "מקום", "לאתויי", "מאי", "לאתויי", "הא", "דתנו", "רבנן", "חורי", "בית", "העליונים", "והתחתונים", "וגג", "היציע", "וגג", "המגדל", "ורפת", "בקר", "ולולין", "ומתבן", "ואוצרות", "יין", "ואוצרות", "שמן", "אין", "צריכין", "בדיקה", "רשב\"ג", "אומר", "מטה", "החולקת", "בתוך", "הבית", "ומפסקת", "צריכה", "בדיקה"]

abbrev exempt449 := ["upper hole","lower hole","veranda roof","closet roof","cowshed","coop","straw","wine","oil"]
abbrev covered449 (divides clearance : Bool) := divides && clearance

theorem textualCase  :
    ((words.drop 13).take 4 = ["חורי", "בית", "העליונים", "והתחתונים"] ∧
     (words.drop 25).take 7 = ["ואוצרות", "יין", "ואוצרות", "שמן", "אין", "צריכין", "בדיקה"]) ∧
    (exempt449.length = 9 ∧ exempt449.drop 7 = ["wine","oil"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d c : Bool) :
    ((words.drop 32).take 9 = ["רשב\"ג", "אומר", "מטה", "החולקת", "בתוך", "הבית", "ומפסקת", "צריכה", "בדיקה"]) ∧
    (covered449 d c = true ↔ d = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.StorageSpacesAndTheDividingBed
