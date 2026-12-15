import VerifiedTalmud.Catalog
/-! 8a:8–9. “This calf for five sela for my son’s redemption” works, while “this calf for my son’s redemption” is ineffective. The first flag is that a value was fixed; the second that the item is worth five sela. Even when the calf is worth five sela, without a fixed value the redemption fails. -/
namespace Talmud.CalfForTheRedemptionOfMySon
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "עגל", "זה", "לפדיון", "בני", "טלית", "זה", "לפדיון", "בני", "לא", "אמר", "כלום", "עגל", "זה", "בחמש", "סלעים", "לפדיון", "בני", "טלית", "זו", "בחמש", "סלעים", "לפדיון", "בני", "בנו", "פדוי"]
def paragraph9 : List String := ["האי", "פדיון", "היכי", "דמי", "אילימא", "דלא", "שוי", "כל", "כמיניה", "אלא", "לאו", "אף", "על", "גב", "דשוי", "וכיון", "דלא", "קייצי", "לא"]

def words : List String := paragraph8 ++ paragraph9
abbrev redeemed (valueFixed worthFive : Bool) := valueFixed && worthFive

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 8 = ["טלית", "זו", "בחמש", "סלעים", "לפדיון", "בני", "בנו", "פדוי"]) ∧
    (redeemed true w = w ∧ redeemed false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 41).take 10 = ["אלא", "לאו", "אף", "על", "גב", "דשוי", "וכיון", "דלא", "קייצי", "לא"]) ∧
    (redeemed v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CalfForTheRedemptionOfMySon
