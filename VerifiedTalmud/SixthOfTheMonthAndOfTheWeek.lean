import VerifiedTalmud.Catalog
/-! 87a:9. Days of the week are numbered from Sunday as 1. The answer assigns the baraita to Rabbi Yosei, for whom the month began on Sunday; the Rabbis began it on Monday. The flag chooses Rabbi Yosei’s reckoning of the new moon. -/
namespace Talmud.SixthOfTheMonthAndOfTheWeek
open Catalog

def words : List String := ["תא", "שמע", "ששי", "ששי", "בחודש", "ששי", "בשבת", "קשיא", "לרבנן", "הא", "נמי", "רבי", "יוסי", "היא", "ששי", "למאי", "רבא", "אמר"]

def weekdayOf (newMoonWeekday day : Nat) : Nat := (newMoonWeekday + day - 2) % 7 + 1
def newMoonWeekday (yoseView : Bool) : Nat := if yoseView then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 3 = ["רבי", "יוסי", "היא"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["ששי", "בחודש", "ששי", "בשבת"]) ∧
    (w = 1 → (w + 6 - 2) % 7 + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["הא", "נמי", "רבי", "יוסי", "היא"]) ∧
    (weekdayOf (newMoonWeekday true) 6 = 6 ∧ weekdayOf (newMoonWeekday false) 6 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixthOfTheMonthAndOfTheWeek
