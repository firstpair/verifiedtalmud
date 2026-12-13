import VerifiedTalmud.Catalog
/-! 69a:2. Only the particular prohibition for the offspring of a cow with undivided hooves. No conclusion about other dietary rules. -/
namespace Talmud.BirthStatusDistinction
open Catalog

def words : List String := ["לא", "לאתויי", "קלוט", "במעי", "פרה", "ואליבא", "דרבי", "שמעון", "דאע\"ג", "דאמר", "רבי", "שמעון", "קלוט", "בן", "פרה", "אסור", "הני", "מילי", "היכא", "דיצא", "לאויר", "העולם", "אבל", "במעי", "אמו", "שרי"]

def named (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 2 = ["דרבי", "שמעון"]) else
  false
def prohibitedHere (solidHoof born : Bool) := solidHoof && born

theorem case (b : Bool) :
    named «shimon-bar-yochai» = true ∧
    (words.drop 12).take 4 = ["קלוט", "בן", "פרה", "אסור"] ∧
    (words.drop 18).take 8 = ["היכא", "דיצא", "לאויר", "העולם", "אבל", "במעי", "אמו", "שרי"] ∧
    (prohibitedHere true b = b) := by
  cases b <;> decide

theorem contrast (h : Bool) :
    named «shimon-bar-yochai» = true ∧
    (words.drop 2).take 3 = ["קלוט", "במעי", "פרה"] ∧
    (words.drop 22).take 4 = ["אבל", "במעי", "אמו", "שרי"] ∧
    (prohibitedHere h true ≠ prohibitedHere h false ↔ h = true) := by
  cases h <;> decide

end Talmud.BirthStatusDistinction
