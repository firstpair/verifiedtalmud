import VerifiedTalmud.Catalog
/-! 24a:1–2. Three sages prohibit it, out of concern that the wineskin may burst before the separation. The baraita is cited to reverse the views: the one who invalidates is concerned that the animal may die, and Rabbi Yehuda validates. -/
namespace Talmud.AnimalAsSukkahWall
open Catalog

def paragraph1 : List String := ["רבי", "יהודה", "ורבי", "יוסי", "ור'", "שמעון", "אוסרין"]
def paragraph2 : List String := ["איפוך", "ר\"מ", "חייש", "למיתה", "ור'", "יהודה", "לא", "חייש", "למיתה", "דתניא", "עשאה", "לבהמה", "דופן", "לסוכה", "ר\"מ", "פוסל", "ורבי", "יהודה", "מכשיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayDrink (separatesLater fearsSkinBursting : Bool) := separatesLater && !fearsSkinBursting
abbrev wallValid (animalWall fearsDeath : Bool) := !(animalWall && fearsDeath)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["ורבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["שמעון", "אוסרין"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["רבי", "יהודה", "ורבי", "יוסי"]) ∧
    (mayDrink true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 4 = ["עשאה", "לבהמה", "דופן", "לסוכה"]) ∧
    (wallValid true true = false ∧ wallValid true false = true ∧ wallValid false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalAsSukkahWall
