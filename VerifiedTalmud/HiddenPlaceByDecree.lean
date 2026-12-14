import VerifiedTalmud.Catalog
/-! 41b:16–17. A true flag means that law is already stated elsewhere, as Rabbi Shimon says it is. The flags record a concealed place and a decree of Scripture for the case. -/
namespace Talmud.HiddenPlaceByDecree
open Catalog

def paragraph16 : List String := ["וסבר", "רבי", "שמעון", "דיה", "כבועלה", "והתניא", "(ויקרא", "טו,", "יח)", "ורחצו", "במים", "וטמאו", "עד", "הערב", "אמר", "ר'", "שמעון", "וכי", "מה", "בא", "זה", "ללמדנו", "אם", "לענין", "נוגע", "בשכבת", "זרע", "הרי", "כבר", "נאמר", "למטה", "או", "איש"]
def paragraph17 : List String := ["אלא", "מפני", "שטומאת", "בית", "הסתרים", "היא", "וטומאת", "בית", "הסתרים", "אינה", "מטמאה", "אלא", "שגזרת", "הכתוב", "הוא"]

def words : List String := paragraph16 ++ paragraph17
abbrev needed (statedBelow : Bool) := !statedBelow
abbrev defiles (hidden decree : Bool) := !hidden || decree

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 9 = ["אם", "לענין", "נוגע", "בשכבת", "זרע", "הרי", "כבר", "נאמר", "למטה"]) ∧
    (needed s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 9 = ["וטומאת", "בית", "הסתרים", "אינה", "מטמאה", "אלא", "שגזרת", "הכתוב", "הוא"]) ∧
    (defiles true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HiddenPlaceByDecree
