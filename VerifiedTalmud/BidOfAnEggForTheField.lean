import VerifiedTalmud.Catalog
/-! 27a:7–8. The flag marks the owner; sums are in sela. The owner adds a fifth and other bidders do not, so on a bid of twenty, the figure the later mishna uses, he pays twenty-four. Consecrated property may be redeemed with goods worth money, so he bid an egg rather than an issar, and with a bid of nothing the added fifth is nothing. The English of this passage is shifted one paragraph after the chapter break, as expected. -/
namespace Talmud.BidOfAnEggForTheField
open Catalog

def paragraph7 : List String := ["מתני׳", "המקדיש", "את", "שדהו", "בשעה", "שאין", "היובל", "אומר", "לו", "פתח", "אתה", "ראשון", "שהבעלים", "נותנין", "חומש", "וכל", "אדם", "אין", "נותנין", "חומש."]
def paragraph8 : List String := ["מעשה", "באחד", "שהקדיש", "שדהו", "מפני", "רעתה", "אמרו", "לו", "פתח", "אתה", "ראשון", "אמר", "הרי", "היא", "שלי", "באיסר", "אמר", "רבי", "יוסי", "לא", "אמר", "זה", "באיסר", "אלא", "בביצה", "שהקדש", "נפדה", "בכסף", "ובשוה", "כסף", "אמר", "לו", "הגעתיך", "נמצא", "מפסיד", "איסר", "ושדהו", "לפניו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev payment (owner : Bool) (bid : Nat) : Nat := if owner then bid + bid / 5 else bid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 8 = ["אומר", "לו", "פתח", "אתה", "ראשון", "שהבעלים", "נותנין", "חומש"]) ∧
    (payment true 20 = 24 ∧ payment false 20 = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 6 = ["לא", "אמר", "זה", "באיסר", "אלא", "בביצה"]) ∧
    (payment true 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BidOfAnEggForTheField
