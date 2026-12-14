import VerifiedTalmud.Catalog
/-! 20b:1–3. The first flag marks a vow tied to such a day, the second that he has been vowing abstinence on that day since then. Rava’s reading of the baraita rests on Shmuel’s condition. The first flag marks a vow made by association, the second that it is associated with an item already forbidden by a vow. -/
namespace Talmud.BondOfVowSinceThatDay
open Catalog

def paragraph1 : List String := ["אלא", "לרבא", "קשיא"]
def paragraph2 : List String := ["אמר", "לך", "רבא", "תריץ", "ואימא", "הכי", "איזהו", "איסר", "נדר", "האמור", "בתורה", "האומר", "הרי", "עלי", "שלא", "אוכל", "בשר", "ושלא", "אשתה", "יין", "כיום", "שמת", "בו", "אביו", "כיום", "שנהרג", "בו", "פלוני", "ואמר", "שמואל", "והוא", "שנדור", "ובא", "מאותו", "היום"]
def paragraph3 : List String := ["מאי", "טעמא", "אמר", "קרא", "(במדבר", "ל,", "ג)", "איש", "כי", "ידור", "נדר", "לה'", "עד", "שידור", "בדבר", "הנדור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev bondValid (likeFatherDeathDay vowedSinceThen : Bool) := likeFatherDeathDay && vowedSinceThen
abbrev takesEffect (associated withVowedItem : Bool) := !associated || withVowedItem

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אלא", "לרבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 3 = ["ואמר", "שמואל", "והוא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 7 = ["ואמר", "שמואל", "והוא", "שנדור", "ובא", "מאותו", "היום"]) ∧
    (bondValid true false = false ∧ bondValid true true = true ∧ bondValid false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 50).take 4 = ["עד", "שידור", "בדבר", "הנדור"]) ∧
    (takesEffect true false = false ∧ takesEffect true true = true ∧ takesEffect false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BondOfVowSinceThatDay
