import VerifiedTalmud.Catalog
/-! 72b:16–17. His bill of divorce is like his gift: if he recovers, a gift made in contemplation of death is retracted, and so is the bill. As with the bill, once he said “give” the gift takes effect even without a formal act of acquisition. -/
namespace Talmud.BillOfDivorceLikeHisGift
open Catalog

def paragraph16 : List String := ["אמר", "רב", "הונא", "גיטו", "כמתנתו", "מה", "מתנתו", "אם", "עמד", "חוזר", "אף", "גיטו", "אם", "עמד", "חוזר"]
def paragraph17 : List String := ["ומה", "גיטו", "אע\"ג", "דלא", "פריש", "כיון", "דאמר", "כתובו", "אע\"ג", "דלא", "אמר", "תנו", "אף", "מתנתו", "כיון", "דאמר", "תנו", "אע\"ג", "דלא", "קנו", "מיניה"]

def words : List String := paragraph16 ++ paragraph17
abbrev validAfterRecovery (recovered conditionalOnDeath : Bool) := !(recovered && conditionalOnDeath)
abbrev giftEffective (saidGive acquisitionMade : Bool) := saidGive || acquisitionMade

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 12 = ["גיטו", "כמתנתו", "מה", "מתנתו", "אם", "עמד", "חוזר", "אף", "גיטו", "אם", "עמד", "חוזר"]) ∧
    (validAfterRecovery true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 27).take 5 = ["אף", "מתנתו", "כיון", "דאמר", "תנו"]) ∧
    (giftEffective true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BillOfDivorceLikeHisGift
