import VerifiedTalmud.Catalog
/-! 120b:12–13. Sources: 0 teruma, 1 first fruits, 2 a liquefied carcass or dissolved leaven. Both of the first carry death and the fifth. From teruma or first fruits together with one of the others. -/
namespace Talmud.ConsecratedLiquidFromTwoSources
open Catalog

def paragraph12 : List String := ["אלא", "גמר", "מתרוייהו", "מתרומה", "ובכורים", "מה", "לתרומה", "ובכורים", "שכן", "חייבין", "עליהם", "מיתה", "וחומש"]
def paragraph13 : List String := ["אלא", "אתיא", "מתרומה", "וחד", "מהנך", "או", "מבכורים", "וחד", "מהנך"]

def words : List String := paragraph12 ++ paragraph13
abbrev deathAndFifth2437 (source : Nat) : Bool := source < 2
abbrev derivable2437 (a b : Nat) : Bool := !(deathAndFifth2437 a && deathAndFifth2437 b)

theorem textualCase  :
    ((words.drop 5).take 8 = ["מה", "לתרומה", "ובכורים", "שכן", "חייבין", "עליהם", "מיתה", "וחומש"]) ∧
    (derivable2437 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["אלא", "אתיא", "מתרומה", "וחד", "מהנך"]) ∧
    (derivable2437 0 2 = true ∧ derivable2437 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedLiquidFromTwoSources
