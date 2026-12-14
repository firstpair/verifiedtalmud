import VerifiedTalmud.Catalog
/-! 24b:4–5. A true flag marks a resident alien. Count the biblical word once and the glosses that explain it. -/
namespace Talmud.AraunahThreshingSledge
open Catalog

def paragraph4 : List String := ["ת\"ש", "(שמואל", "ב", "כד,", "כב)", "ויאמר", "ארונה", "אל", "דוד", "יקח", "ויעל", "אדוני", "המלך", "(את)", "הטוב", "בעיניו", "(ואת)", "[ראה]", "הבקר", "לעולה", "והמוריגים", "וכלי", "הבקר", "לעצים", "אמר", "רב", "נחמן", "ארונה", "גר", "תושב", "היה"]
def paragraph5 : List String := ["מאי", "מוריגים", "אמר", "עולא", "מטה", "של", "טורביל", "מאי", "מטה", "של", "טורביל", "עיזא", "דקורקסא", "דדיישן", "אמר", "רב", "יוסף", "מאי", "קרא", "(ישעיהו", "מא,", "טו)", "הנה", "שמתיך", "למורג", "חרוץ", "חדש", "בעל", "פיפיות", "תדוש", "הרים", "ותדוק", "וגבעות", "כמוץ", "תשים"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayOffer (residentAlien : Bool) := residentAlien

def inPassage (p : Person) : Bool :=
  if p = «araunah» then decide ((words.drop 6).take 1 = ["ארונה"]) else
  if p = «king-david» then decide ((words.drop 8).take 1 = ["דוד"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 25).take 2 = ["רב", "נחמן"]) else
  if p = «ulla» then decide ((words.drop 34).take 1 = ["עולא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 46).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «araunah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 4 = ["ארונה", "גר", "תושב", "היה"]) ∧
    (mayOffer r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Nat) :
    (inPassage «araunah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 31).take 7 = ["מאי", "מוריגים", "אמר", "עולא", "מטה", "של", "טורביל"]) ∧
    (g = 2 → 1 + g = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AraunahThreshingSledge
