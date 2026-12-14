import VerifiedTalmud.Catalog
/-! 113b:18. The first flag marks a fellow townsman, the second this year’s land and head tax. The first flag marks a past year, the second that the king has been appeased for it. -/
namespace Talmud.TownsmanPledgedForTownsmansTax
open Catalog

def words : List String := ["ואמר", "רבא", "בר", "מתא", "אבר", "מתא", "מיעבט", "וה\"מ", "דברלא", "ארעא", "וכרגא", "דהאי", "שתא", "אבל", "שתא", "דחליף", "הואיל", "ואפייס", "מלכא", "חליף"]

abbrev pledgeable (sameTown thisYearTax : Bool) := sameTown && thisYearTax
abbrev pastYearCollectible (pastYear kingAppeased : Bool) := !(pastYear && kingAppeased)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ואמר", "רבא", "בר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["בר", "מתא", "אבר", "מתא", "מיעבט"]) ∧
    (pledgeable true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["אבל", "שתא", "דחליף", "הואיל", "ואפייס", "מלכא", "חליף"]) ∧
    (pastYearCollectible true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TownsmanPledgedForTownsmansTax
