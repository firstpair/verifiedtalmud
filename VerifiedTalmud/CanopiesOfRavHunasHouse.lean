import VerifiedTalmud.Catalog
/-! 138a:14–16. The first flag marks a covering with a roof, the second spreading rather than dismantling. The canopies were spread in the evening and lay on the ground in the morning, so dismantling them on Shabbat is permitted. A curtain has no roof, so both spreading and dismantling it are permitted; spreading is forbidden only for a covering with a roof, which makes a tent. -/
namespace Talmud.CanopiesOfRavHunasHouse
open Catalog

def paragraph14 : List String := ["אמר", "רב", "יוסף", "חזינא", "להו", "לכילי", "דבי", "רב", "הונא", "דמאורתא", "נגידו", "ומצפרא", "חביטא", "רמיא"]
def paragraph15 : List String := ["אמר", "רב", "משום", "רבי", "חייא", "וילון", "מותר", "לנטותו", "ומותר", "לפורקו"]
def paragraph16 : List String := ["ואמר", "שמואל", "משום", "רבי", "חייא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayDo (roofed spreading : Bool) : Bool := !roofed || !spreading

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "חזינא"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 3 = ["דבי", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["אמר", "רב", "משום"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 16).take 4 = ["משום", "רבי", "חייא", "וילון"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 3 = ["ואמר", "שמואל", "משום"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 5 = ["דמאורתא", "נגידו", "ומצפרא", "חביטא", "רמיא"]) ∧
    (mayDo r false = true ∧ (mayDo r s = false → s = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["וילון", "מותר", "לנטותו", "ומותר", "לפורקו"]) ∧
    (mayDo false s = true ∧ mayDo true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CanopiesOfRavHunasHouse
