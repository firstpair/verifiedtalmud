import VerifiedTalmud.Catalog
/-! 7a:13–14. The number is the value of the gold, the flag says it lies closer to this holder. They divide the gold equally. No: the other can say “why divide this way and not that way?”, so his share is the same as when the gold lies in the middle. -/
namespace Talmud.GoldCloseToOneHolder
open Catalog

def paragraph13 : List String := ["אמר", "רבא", "אם", "היתה", "טלית", "מוזהבת", "חולקין", "פשיטא", "לא", "צריכא", "דקאי", "דהבא", "בי", "מצעי"]
def paragraph14 : List String := ["הא", "נמי", "פשיטא", "לא", "צריכא", "דמיקרב", "לגבי", "דחד", "מהו", "דתימא", "דא\"ל", "פלוג", "הכי", "קמ\"ל", "דא\"ל", "מאי", "חזית", "דפלגת", "הכי", "פלוג", "הכי:"]

def words : List String := paragraph13 ++ paragraph14
abbrev goldShare (total : Nat) (closerToHim : Bool) : Nat := total / 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["אם", "היתה", "טלית", "מוזהבת", "חולקין"]) ∧
    (goldShare (2 * n) false = n) := by
  refine ⟨by decide, ?_⟩
  unfold goldShare
  omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["מאי", "חזית", "דפלגת", "הכי"]) ∧
    (goldShare (2 * n) true = goldShare (2 * n) false) := by
  refine ⟨by decide, ?_⟩
  unfold goldShare
  omega

end Talmud.GoldCloseToOneHolder
