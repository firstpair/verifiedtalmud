import VerifiedTalmud.Catalog
/-! 29b:11–13. The first flag marks a sale to a gentile, the second a sale abroad. Either frees him. Rav Anan heard both rulings from Mar Shmuel but forgot which sale is reversed. Rav Yosef (rav-yosef-b-chiyya) infers from the baraita: since the slave needs a bill of manumission from his second master, the sale abroad is not reversed. -/
namespace Talmud.TwoRulingsHeardFromShmuel
open Catalog

def paragraph11 : List String := ["אמר", "רב", "ענן", "שמעית", "מיניה", "דמר", "שמואל", "תרתי", "חדא", "הך", "ואידך", "המוכר", "עבדו", "לעובד", "כוכבים", "או", "בחוצה", "לארץ", "יצא", "לחירות"]
def paragraph12 : List String := ["חדא", "הדרי", "זביני", "וחדא", "לא", "הדרי", "זביני", "ולא", "ידענא", "הי", "מיניה"]
def paragraph13 : List String := ["אמר", "רב", "יוסף", "ניחזי", "אנן", "מדתניא", "בברייתא", "המוכר", "עבדו", "בחו\"ל", "יצא", "לחירות", "וצריך", "גט", "שיחרור", "מרבו", "שני", "ש\"מ", "מדקרי", "ליה", "לשני", "רבו", "אלמא", "לא", "הדרי", "זביני", "וכי", "קאמר", "שמואל", "הכא", "אינה", "מכורה", "ומעות", "חוזרין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev goesFree (toGentile abroad : Bool) : Bool := toGentile || abroad
abbrev heardFrom (p : Person) : Option Person := if p = «rav-anan» then some «shmuel-(amora)» else none
abbrev billFromSecondMaster (saleReversed : Bool) : Bool := !saleReversed

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["דמר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (g a : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 9 = ["המוכר", "עבדו", "לעובד", "כוכבים", "או", "בחוצה", "לארץ", "יצא", "לחירות"]) ∧
    (goesFree g a = true ↔ (g = true ∨ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem consequence  :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 43).take 5 = ["וצריך", "גט", "שיחרור", "מרבו", "שני"]) ∧
    (heardFrom «rav-anan» = some «shmuel-(amora)» ∧ billFromSecondMaster false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRulingsHeardFromShmuel
