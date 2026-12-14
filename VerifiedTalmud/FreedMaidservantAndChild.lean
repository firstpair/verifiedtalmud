import VerifiedTalmud.Catalog
/-! 69a:1–2. For Rabbi Yosei HaGelili the child follows the mother; the second flag marks the Sages’ view that the master’s words stand. Rava moves the proof text to Rabbi Yosei HaGelili’s statement. -/
namespace Talmud.FreedMaidservantAndChild
open Catalog

def paragraph1 : List String := ["האומר", "לשפחתו", "הרי", "את", "בת", "חורין", "וולדך", "עבד", "הולד", "כמותה", "דברי", "ר'", "יוסי", "הגלילי", "וחכ\"א", "דבריו", "קיימים", "משום", "שנאמר", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה"]
def paragraph2 : List String := ["מאי", "תלמודא", "אמר", "רבא", "אדרבי", "יוסי", "הגלילי"]

def words : List String := paragraph1 ++ paragraph2
abbrev childFree (motherFreed wordsStand : Bool) := motherFreed && !wordsStand
abbrev explains (p : Person) : Option Person := if p = «rava» then some «rabbi-yose-hagelili» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 12).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rava» then decide ((words.drop 28).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 2 = ["הולד", "כמותה"]) ∧
    (childFree true false = true ∧ childFree m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["אדרבי", "יוסי", "הגלילי"]) ∧
    (explains «rava» = some «rabbi-yose-hagelili») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FreedMaidservantAndChild
