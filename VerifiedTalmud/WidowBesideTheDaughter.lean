import VerifiedTalmud.Catalog
/-! 140b:1–2. The first flag marks a small estate, the second the party that yields. Where the estate is large, no one need go begging. A widow beside the daughter is like a daughter beside the brothers: in a small estate she is maintained and the other must go begging. Rabbi Assi is the Amora. -/
namespace Talmud.WidowBesideTheDaughter
open Catalog

def paragraph1 : List String := ["בת", "אשתו", "מהו", "שתמעט", "בנכסים", "אלמנתו", "מהו", "שתמעט", "בנכסים", "אלמנתו", "ובת", "אי", "זה", "מהן", "קודמת"]
def paragraph2 : List String := ["אמר", "ליה", "זיל", "האידנא", "ותא", "למחר", "כי", "אתא", "אמר", "ליה", "פשוט", "מיהת", "חדא", "דאמר", "רבי", "אבא", "אמר", "רבי", "אסי", "עשו", "אלמנה", "אצל", "הבת", "כבת", "אצל", "האחין", "בנכסים", "מועטין", "מה", "בת", "אצל", "אחין", "הבת", "ניזונת", "והאחין", "ישאלו", "על", "הפתחים", "אף", "אלמנה", "אצל", "הבת", "אלמנה", "ניזונת", "והבת", "תשאל", "על", "הפתחים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev begs (smallEstate juniorParty : Bool) : Bool := smallEstate && juniorParty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 28).take 3 = ["דאמר", "רבי", "אבא"]) else
  if p = «rabbi-assi» then decide ((words.drop 31).take 3 = ["אמר", "רבי", "אסי"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 9).take 6 = ["אלמנתו", "ובת", "אי", "זה", "מהן", "קודמת"]) ∧
    (begs false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 34).take 7 = ["עשו", "אלמנה", "אצל", "הבת", "כבת", "אצל", "האחין"]) ∧
    (begs true true = true ∧ begs true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowBesideTheDaughter
