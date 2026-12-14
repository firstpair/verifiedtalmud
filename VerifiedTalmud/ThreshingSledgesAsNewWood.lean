import VerifiedTalmud.Catalog
/-! 22a:4–5. The first flag says the wood was used before, the second that it is new. The sledges were new, so they were fit; used wood is not. Step 0: Ulla says a turbal bed; step 1: Rav Yehuda explains that as the serrated threshing board; step 2: Rav Yosef gives the verse from Isaiah. -/
namespace Talmud.ThreshingSledgesAsNewWood
open Catalog

def paragraph4 : List String := ["ועתיקי", "לא", "והכתיב", "(שמואל", "ב", "כד,", "כב)", "ויאמר", "ארונה", "אל", "דוד", "יקח", "ויעל", "אדוני", "המלך", "הטוב", "בעיניו", "ראה", "הבקר", "לעולה", "והמוריגים", "וכלי", "הבקר", "לעצים", "הכא", "נמי", "בחדתי"]
def paragraph5 : List String := ["מאי", "מוריגים", "אמר", "עולא", "מטה", "של", "טרבל", "מאי", "מטה", "של", "טרבל", "אמר", "רב", "יהודה", "עיזא", "דקורקסא", "דדשו", "בה", "דשתאי", "אמר", "רב", "יוסף", "מאי", "קראה", "(ישעיהו", "מא,", "טו)", "הנה", "שמתיך", "למורג", "חרוץ", "חדש", "בעל", "פיפיות", "תדוש", "הרים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev fitWood (used isNew : Bool) : Bool := isNew
abbrev explainer (step : Nat) : Person := if step = 0 then «ulla» else if step = 1 then «rav-yehudah-b-yechezkel» else «rav-yosef-b-chiyya»

def inPassage (p : Person) : Bool :=
  if p = «araunah» then decide ((words.drop 7).take 2 = ["ויאמר", "ארונה"]) else
  if p = «king-david» then decide ((words.drop 9).take 2 = ["אל", "דוד"]) else
  if p = «ulla» then decide ((words.drop 29).take 2 = ["אמר", "עולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 38).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 46).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «araunah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 3 = ["הכא", "נמי", "בחדתי"]) ∧
    (fitWood u true = true ∧ fitWood true false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «araunah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 31).take 3 = ["מטה", "של", "טרבל"]) ∧
    (explainer 0 = «ulla» ∧ explainer 1 = «rav-yehudah-b-yechezkel» ∧ explainer 2 = «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreshingSledgesAsNewWood
