import VerifiedTalmud.Catalog
/-! 26b:9–10. At first he classed it as an accessory of an accessory, which is permitted. Direct use by the scroll makes it forbidden. Level 1 is an accessory of sanctity and level 2 an accessory of an accessory. -/
namespace Talmud.ChairAndCurtainRevised
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "מריש", "הוה", "אמינא", "האי", "כורסיא", "תשמיש", "דתשמיש", "הוא", "ושרי", "כיון", "דחזינא", "דמותבי", "עלויה", "ס\"ת", "אמינא", "תשמיש", "קדושה", "הוא", "ואסור"]
def paragraph10 : List String := ["ואמר", "רבא", "מריש", "הוה", "אמינא", "האי", "פריסא", "תשמיש", "דתשמיש", "הוא", "כיון", "דחזינא", "דעייפי", "ליה", "ומנחי", "סיפרא", "עלויה", "אמינא", "תשמיש", "קדושה", "הוא", "ואסור"]

def words : List String := paragraph9 ++ paragraph10
abbrev revised (p : Person) : Bool := decide (p = «rava»)
abbrev permitted (scrollPlacedOn : Bool) := !scrollPlacedOn
abbrev remove (direct : Bool) : Nat := if direct then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 10 = ["כיון", "דחזינא", "דמותבי", "עלויה", "ס\"ת", "אמינא", "תשמיש", "קדושה", "הוא", "ואסור"]) ∧
    (revised «rava» = true ∧ permitted true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 35).take 3 = ["ומנחי", "סיפרא", "עלויה"]) ∧
    (remove d = 1 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ChairAndCurtainRevised
