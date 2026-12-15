import VerifiedTalmud.Catalog
/-! 26b:1–3. The first flag says the item is an animal, the second that the money was specified. Specified money buys the offering it was named for. The rule on unallocated funds applies only to money; an animal is treated as allocated even without specification, because each animal fits only one offering. -/
namespace Talmud.NaziriteMoneyAndAnimalsAllocated
open Catalog

def paragraph1 : List String := ["תניא", "כוותיה", "דרבא", "אלו", "לחטאתי", "והשאר", "לשאר", "נזירותי", "דמי", "חטאת", "ילכו", "לים", "המלח", "והשאר", "יביא", "חציו", "לעולה", "וחציו", "לשלמים", "ומועלין", "בכולן", "ואין", "מועלין", "במקצתן"]
def paragraph2 : List String := ["אלו", "לעולתי", "והשאר", "לשאר", "נזירותי", "דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן", "והשאר", "יפלו", "לנדבה", "ומועלין", "בכולן", "ואין", "מועלין", "במקצתן"]
def paragraph3 : List String := ["א\"ר", "הונא", "אמר", "רב", "לא", "שנו", "אלא", "מעות", "אבל", "בהמה", "הרי", "היא", "כמפורשת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev treatedAsAllocated (isAnimal specified : Bool) : Bool := isAnimal || specified

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["כוותיה", "דרבא"]) else
  if p = «rav-huna» then decide ((words.drop 44).take 3 = ["הונא", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 45).take 4 = ["אמר", "רב", "לא", "שנו"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 4 = ["דמי", "עולה", "יביאו", "עולה"]) ∧
    (treatedAsAllocated false true = true ∧ treatedAsAllocated false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 51).take 5 = ["אבל", "בהמה", "הרי", "היא", "כמפורשת"]) ∧
    (treatedAsAllocated true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteMoneyAndAnimalsAllocated
