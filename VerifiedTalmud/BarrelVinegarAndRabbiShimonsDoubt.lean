import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 79a:13–14. Status 2 is definite impurity, 1 is doubt; for the Rabbis the ritual bath found lacking makes the items definite, the barrel found vinegar only doubtful. The barrel follows Rabbi Shimon (bar Yoḥai, in a baraita), who treats the ritual bath as a doubt too, so both cases get the same status. -/
namespace Talmud.BarrelVinegarAndRabbiShimonsDoubt
open Catalog

def paragraph13 : List String := ["ורמינן", "חבית", "אמקוה", "מ\"ש", "דהכא", "ודאי", "ומ\"ש", "דהכא", "ספק"]
def paragraph14 : List String := ["ואמר", "רב", "חנינא", "מסוריא", "מאן", "תנא", "חבית", "רבי", "שמעון", "היא", "דגבי", "מקוה", "נמי", "ספיקא", "משוי"]

def words : List String := paragraph13 ++ paragraph14
abbrev status (rabbiShimon mikveh : Bool) : Nat := if rabbiShimon then 1 else if mikveh then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-from-syria» then decide ((words.drop 10).take 3 = ["רב", "חנינא", "מסוריא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanina-from-syria» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ורמינן", "חבית", "אמקוה"]) ∧
    (status false true = 2 ∧ status false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hanina-from-syria» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 11 = ["מאן", "תנא", "חבית", "רבי", "שמעון", "היא", "דגבי", "מקוה", "נמי", "ספיקא", "משוי"]) ∧
    (status true true = status true false ∧ status true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelVinegarAndRabbiShimonsDoubt
