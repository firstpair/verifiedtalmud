import VerifiedTalmud.Catalog
/-! 91a:13–14. Rav Naḥman objects that Rav Huna’s report in Rav’s name gave the ruling without naming Rabbi Shimon. An anonymous ruling credits no one, but naming Rabbi Shimon could be taken to cover the earlier case as well. -/
namespace Talmud.RulingInShimonsName
open Catalog

def paragraph13 : List String := ["נשאת", "שלא", "ברשות", "וכו':", "אמר", "רב", "הונא", "אמר", "רב", "הכי", "הלכתא", "א\"ל", "רב", "נחמן", "גנבא", "גנובי", "למה", "לך", "אי", "סבירא", "לך", "כרבי", "שמעון", "אימא", "הלכה", "כרבי", "שמעון", "דשמעתיך", "כרבי", "שמעון", "קאזלה"]
def paragraph14 : List String := ["וכי", "תימא", "אי", "אמינא", "הלכה", "כרבי", "שמעון", "משמע", "אפילו", "בקמייתא", "אימא", "הלכה", "כר'", "שמעון", "באחרונה", "קשיא"]

def words : List String := paragraph13 ++ paragraph14
abbrev credited (named : Bool) : Option Person := if named then some «shimon-bar-yochai» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "הכי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 1 = ["נחמן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 9 = ["אי", "סבירא", "לך", "כרבי", "שמעון", "אימא", "הלכה", "כרבי", "שמעון"]) ∧
    (credited true = some «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 3 = ["משמע", "אפילו", "בקמייתא"]) ∧
    (credited false = none ∧ credited true ≠ credited false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RulingInShimonsName
