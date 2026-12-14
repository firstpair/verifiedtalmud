import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33a:5–6. Count the two requirements once each. The first flag marks misuse of consecrated property. The second marks intent directed at a permitted object. -/
namespace Talmud.ShearedWoolMisuse
open Catalog

def paragraph5 : List String := ["והא", "רב", "פפא", "הוא", "דאמר", "דאבא", "שאול", "תרתי", "בעי", "אלא", "ש\"מ", "הדר", "ביה"]
def paragraph6 : List String := ["מר", "בריה", "דרבנא", "אמר", "הכי", "קאמר", "לא", "אם", "אמרת", "בשאר", "מצות", "שלא", "עשה", "בהן", "שאין", "מתכוין", "כמתכוין", "שאם", "נתכוין", "לחתוך", "את", "התלוש", "וחתך", "את", "המחובר", "שפטור", "תאמר", "במעילה", "שאם", "נתכוין", "להתחמם", "בגיזי", "חולין", "ונתחמם", "בגיזי", "עולה", "שמעל"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (misuse intendedSecular : Bool) := misuse || !intendedSecular

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rabbana» then decide ((words.drop 13).take 3 = ["מר", "בריה", "דרבנא"]) else
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «abba-shaul» then decide ((words.drop 5).take 2 = ["דאבא", "שאול"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «mar-b-rabbana» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 5).take 4 = ["דאבא", "שאול", "תרתי", "בעי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «mar-b-rabbana» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 31).take 8 = ["נתכוין", "לחתוך", "את", "התלוש", "וחתך", "את", "המחובר", "שפטור"] ∧
     (words.drop 46).take 4 = ["ונתחמם", "בגיזי", "עולה", "שמעל"]) ∧
    (liable m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShearedWoolMisuse
