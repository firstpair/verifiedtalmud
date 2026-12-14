import VerifiedTalmud.Catalog
/-! 57a:11. The narrative assigns the same numerical count to calves and jars. This is a literary count with no conversion between the units. Check the two repeated number phrases in the Hebrew and the change to forty seahs for dessert. -/
namespace Talmud.NarbaiEqualHundreds
open Catalog

def words : List String := ["אמרו", "עליו", "על", "יוחנן", "בן", "נרבאי", "שהיה", "אוכל", "ג'", "מאות", "עגלים", "ושותה", "ג'", "מאות", "גרבי", "יין", "ואוכל", "ארבעים", "סאה", "גוזלות", "בקינוח", "סעודה", "אמרו", "כל", "ימיו", "של", "יוחנן", "בן", "נרבאי", "לא", "נמצא", "נותר", "במקדש", "מאי", "סלקא", "ביה", "ביששכר", "איש", "כפר", "ברקאי", "אמרי", "מלכא", "ומלכתא", "הוו", "יתבי", "מלכא", "אמר", "גדיא", "יאי", "ומלכתא", "אמרה", "אימרא", "יאי", "אמרו", "מאן", "מוכח", "כהן", "גדול", "דקא", "מסיק", "קרבנות", "כל", "יומא", "אתא", "איהו"]

def calves : Nat := 3 * 100
def jars : Nat := 3 * 100
def birdsMeasure : Nat := 40

theorem textualCase  :
    ((words.drop 3).take 3 = ["יוחנן", "בן", "נרבאי"] ∧
     (words.drop 8).take 3 = ["ג'", "מאות", "עגלים"] ∧
     (words.drop 12).take 4 = ["ג'", "מאות", "גרבי", "יין"]) ∧
    (calves = jars ∧ calves = 300) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["ואוכל", "ארבעים", "סאה", "גוזלות", "בקינוח", "סעודה"]) ∧
    (((words.drop 8).take 3).take 2 = ((words.drop 12).take 4).take 2 ∧ ((words.drop 8).take 2) ≠ ((words.drop 17).take 2) ∧ birdsMeasure < jars) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NarbaiEqualHundreds
