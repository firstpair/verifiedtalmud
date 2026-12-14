import VerifiedTalmud.Catalog
/-! 8a:12–13. She is betrothed and he must complete the payment: of the hundred, ninety-nine remain. Mark a stipulation “on condition” and the time it is fulfilled. One who says “on condition” is like one who says “from now”, so it takes effect from the start (time 0) once fulfilled. -/
namespace Talmud.BetrothedWithOneDinarOfAHundred
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "אלעזר", "התקדשי", "לי", "במנה", "ונתן", "לה", "דינר", "הרי", "זו", "מקודשת", "וישלים", "מאי", "טעמא", "כיון", "דאמר", "לה", "מנה", "ויהב", "לה", "דינר", "כמאן", "דאמר", "לה", "על", "מנת", "דמי"]
def paragraph13 : List String := ["ואמר", "רב", "הונא", "אמר", "רב", "כל", "האומר", "ע\"מ", "כאומר", "מעכשיו", "דמי"]

def words : List String := paragraph12 ++ paragraph13
abbrev remainder (promised paid : Nat) : Nat := promised - paid
abbrev effectiveFrom (onCondition : Bool) (fulfilledAt : Nat) : Nat := if onCondition then 0 else fulfilledAt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "אלעזר", "התקדשי"]) else
  if p = «rav-huna» then decide ((words.drop 28).take 3 = ["ואמר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 31).take 3 = ["אמר", "רב", "כל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["הרי", "זו", "מקודשת", "וישלים"]) ∧
    (remainder 100 1 = 99) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 3 = ["כאומר", "מעכשיו", "דמי"]) ∧
    (effectiveFrom true 5 = 0 ∧ effectiveFrom false 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedWithOneDinarOfAHundred
