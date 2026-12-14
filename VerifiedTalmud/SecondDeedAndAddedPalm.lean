import VerifiedTalmud.Catalog
/-! 89b:19–20. The first flag marks two deeds, the second that they record the same sale; together the second deed annuls the first. If the second deed adds a palm tree, it was written for the addition and does not cancel the first; the second flag marks the addition. -/
namespace Talmud.SecondDeedAndAddedPalm
open Catalog

def paragraph19 : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "נחמן", "אמר", "שמואל", "דאמר", "ר\"נ", "אמר", "שמואל", "שני", "שטרות", "היוצאין", "בזה", "אחר", "זה", "ביטל", "שני", "את", "הראשון"]
def paragraph20 : List String := ["לאו", "אתמר", "עלה", "אמר", "רב", "פפא", "ומודה", "רב", "נחמן", "דאי", "אוסיף", "ביה", "דיקלא", "לתוספת", "כתביה", "הכא", "נמי", "בדאוסיף", "לה"]

def words : List String := paragraph19 ++ paragraph20
abbrev secondCancels (twoDeeds sameSale : Bool) := twoDeeds && sameSale
abbrev cancelsFirst (sameSale addedPalm : Bool) := sameSale && !addedPalm

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 4 = ["דרב", "נחמן", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["שמואל", "דאמר"]) else
  if p = «rav-pappa» then decide ((words.drop 24).take 4 = ["אמר", "רב", "פפא", "ומודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 17).take 4 = ["ביטל", "שני", "את", "הראשון"]) ∧
    (secondCancels true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 30).take 4 = ["דאי", "אוסיף", "ביה", "דיקלא"]) ∧
    (cancelsFirst s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondDeedAndAddedPalm
