import VerifiedTalmud.Catalog
/-! 18a:4–6. A true flag means the levirate bond counts even without a declaration. The baraita permits levirate marriage, which the model allows only when the bond does not count. -/
namespace Talmud.BondWithoutDeclaration
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "הוא", "הדין", "דאע\"ג", "דלא", "עבד", "בה", "מאמר", "שניה", "מחלץ", "חלצה", "יבומי", "לא", "מייבמה"]
def paragraph5 : List String := ["והא", "דקתני", "מאמר", "לאפוקי", "מב\"ש", "דאמרי", "מאמר", "קונה", "קנין", "גמור", "קמ\"ל"]
def paragraph6 : List String := ["איתיביה", "אביי", "שני", "אחין", "בעולם", "אחד", "ומת", "אחד", "מהן", "בלא", "ולד", "ועמד", "השני", "הזה", "לעשות", "מאמר", "ביבמתו", "ולא", "הספיק", "לעשות", "בה", "מאמר", "עד", "שנולד", "לו", "אח", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "או", "חולצת", "או", "מתייבמת", "ואי", "אמרת", "יש", "זיקה", "הויא", "לה", "צרת", "אשת", "אחיו", "שלא", "היה", "בעולמו", "בזיקה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayMarry (bond : Bool) := !bond

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["שניה", "מחלץ", "חלצה", "יבומי", "לא", "מייבמה"]) ∧
    (mayMarry b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 61).take 5 = ["ושניה", "או", "חולצת", "או", "מתייבמת"]) ∧
    (mayMarry b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BondWithoutDeclaration
