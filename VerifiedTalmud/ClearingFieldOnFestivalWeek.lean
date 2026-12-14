import VerifiedTalmud.Catalog
/-! 10b:5–7. Moving earth from mound to mound shows the aim is a threshing floor. Casting a mound into a furrow shows the aim is to prepare the ground, which is prohibited. Taking the large twigs and leaving the small ones shows the aim is firewood. Taking both shows the aim is the ground. -/
namespace Talmud.ClearingFieldOnFestivalWeek
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "מאן", "דמתקיל", "ארעא", "אדעתא", "דבי", "דרי", "שרי", "אדעתא", "דארעא", "אסיר"]
def paragraph6 : List String := ["היכי", "דמי", "מוליא", "במוליא", "ונצא", "בנצא", "אדעתא", "דבי", "דרי", "שקל", "מוליא", "ושדא", "בנצא", "אדעתא", "דארעא"]
def paragraph7 : List String := ["ואמר", "רבא", "האי", "מאן", "דזכי", "זיכי", "אדעתא", "דציבי", "שרי", "אדעתא", "דארעא", "אסיר", "היכי", "דמי", "שקיל", "רברבי", "ושביק", "זוטרי", "אדעתא", "דציבי", "שקל", "רברבי", "וזוטרי", "אדעתא", "דארעא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev levellingAllowed (moundToMound moundToFurrow : Bool) := moundToMound && !moundToFurrow
abbrev gatheringAllowed (takesLarge takesSmall : Bool) := takesLarge && !takesSmall

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מאן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["שקל", "מוליא", "ושדא", "בנצא", "אדעתא", "דארעא"]) ∧
    (levellingAllowed true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 6 = ["שקיל", "רברבי", "ושביק", "זוטרי", "אדעתא", "דציבי"]) ∧
    (gatheringAllowed true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ClearingFieldOnFestivalWeek
