import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97b:7–9. The Gemara asks how Rabbi Yehuda can let a barrel be passed on, given this Mishnah. Reish Lakish explains in the name of Levi the Elder that only the water passes from barrel to barrel, and Rabbi Yehuda holds that water has no substance. -/
namespace Talmud.WaterPouredBetweenBarrels
open Catalog

def paragraph7 : List String := ["רבי", "יהודה", "אומר", "נותן", "אדם", "חבית:", "ולית", "ליה", "לרבי", "יהודה", "הא", "דתנן", "הבהמה", "והכלים", "כרגלי", "הבעלים"]
def paragraph8 : List String := ["אמר", "ריש", "לקיש", "משום", "לוי", "סבא", "הכא", "במאי", "עסקינן", "במערן", "מחבית", "לחבית", "ורבי", "יהודה", "לטעמיה", "דאמר", "מים", "אין", "בהם", "ממש"]
def paragraph9 : List String := ["דתנן", "רבי", "יהודה", "פוטר", "במים", "מפני", "שאין", "בהן", "ממש"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev boundByOwnersLimit (isVessel hasSubstance : Bool) := isVessel || hasSubstance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «levi-sava» then decide ((words.drop 20).take 2 = ["לוי", "סבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 6 = ["רבי", "יהודה", "אומר", "נותן", "אדם", "חבית:"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «levi-sava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["הבהמה", "והכלים", "כרגלי", "הבעלים"]) ∧
    (boundByOwnersLimit true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «levi-sava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 3 = ["במערן", "מחבית", "לחבית"] ∧
     (words.drop 37).take 8 = ["רבי", "יהודה", "פוטר", "במים", "מפני", "שאין", "בהן", "ממש"]) ∧
    (boundByOwnersLimit false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WaterPouredBetweenBarrels
