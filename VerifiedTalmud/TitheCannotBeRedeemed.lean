import VerifiedTalmud.Catalog
/-! 5b:12–13. Abaye holds that an act the Torah forbids is nevertheless effective, yet the mishna says the tithe has no redemption. The first flag marks Abaye’s rule, the second a case derived from the firstborn by verbal analogy. The tithe is different because it is derived from the firstborn by the analogy of “passing”: there redemption is ineffective whatever the general rule. -/
namespace Talmud.TitheCannotBeRedeemed
open Catalog

def paragraph12 : List String := ["והרי", "מעשר", "דאמר", "רחמנא", "לא", "יגאל", "ותנן", "יש", "להן", "פדיון", "ולתמורותיהן", "חוץ", "מן", "הבכור", "ומן", "המעשר", "אלמא", "לא", "מהני", "תיובתא", "דאביי"]
def paragraph13 : List String := ["אמר", "לך", "שאני", "התם", "דיליף", "עברה", "עברה", "מבכור"]

def words : List String := paragraph12 ++ paragraph13
abbrev redemptionEffective (abayeRule derivedFromFirstborn : Bool) : Bool := abayeRule && !derivedFromFirstborn

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 2 = ["תיובתא", "דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 5 = ["אלמא", "לא", "מהני", "תיובתא", "דאביי"]) ∧
    (redemptionEffective true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 4 = ["דיליף", "עברה", "עברה", "מבכור"]) ∧
    (redemptionEffective a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TitheCannotBeRedeemed
