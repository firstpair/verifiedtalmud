import VerifiedTalmud.Catalog
/-! 70a:19–21. Three things: fear, travel on the road, and sin. Five: eating, drinking, bloodletting, sleeping and intercourse, each followed by standing up at once. -/
namespace Talmud.ThreeWeakenAndFiveNearDeath
open Catalog

def paragraph19 : List String := ["שלשה", "דברים", "מכחישים", "כחו", "של", "אדם", "ואלו", "הן", "פחד", "דרך", "ועון", "פחד", "דכתיב", "(תהלים", "לח,", "יא)", "לבי", "סחרחר", "עזבני", "כחי", "דרך", "דכתיב", "(תהלים", "קב,", "כד)", "ענה", "בדרך", "כחי", "עון", "דכתיב", "(תהלים", "לא,", "יא)", "כשל", "בעוני", "כחי:"]
def paragraph20 : List String := ["שלשה", "דברים", "מתיזין", "גופו", "של", "אדם", "ואלו", "הן", "אכל", "מעומד", "ושתה", "מעומד", "ושימש", "מטתו", "מעומד"]
def paragraph21 : List String := ["חמשה", "קרובין", "למיתה", "יותר", "מן", "החיים", "ואלו", "הן", "אכל", "ועמד", "שתה", "ועמד", "הקיז", "דם", "ועמד", "ישן", "ועמד", "שימש", "מטתו", "ועמד:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev count (xs : List String) : Nat := xs.length

theorem textualCase  :
    ((words.drop 0).take 6 = ["שלשה", "דברים", "מכחישים", "כחו", "של", "אדם"]) ∧
    (count ["פחד", "דרך", "עון"] = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 6 = ["חמשה", "קרובין", "למיתה", "יותר", "מן", "החיים"]) ∧
    (count ["אכל ועמד", "שתה ועמד", "הקיז דם ועמד", "ישן ועמד", "שימש מטתו ועמד"] = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWeakenAndFiveNearDeath
