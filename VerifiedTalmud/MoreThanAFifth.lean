import VerifiedTalmud.Catalog
/-! 28a:11. A fifth of his property. Of five parts, one is within the limit and two are beyond it. The first flag marks Rabbi Yeshevav (false marks Rabbi Akiva), the second selects the first version. In the first Rabbi Yeshevav is the colleague who restrained; in the second he is the giver and Rabbi Akiva restrained him. -/
namespace Talmud.MoreThanAFifth
open Catalog

def words : List String := ["מעשה", "באחד", "שבקש", "לבזבז", "יותר", "מחומש", "ולא", "הניחו", "לו", "חבריו", "ומנו", "רבי", "ישבב", "ואמרי", "לה", "רבי", "ישבב", "ולא", "הניחו", "לו", "חביריו", "ומנו", "רבי", "עקיבא:"]

abbrev exceedsFifth (gift estate : Nat) := decide (estate < 5 * gift)
abbrev restrainer (isYeshevav firstVersion : Bool) := isYeshevav == firstVersion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yeshevav» then decide ((words.drop 10).take 3 = ["ומנו", "רבי", "ישבב"]) else
  if p = «rabbi-akiva» then decide ((words.drop 20).take 3 = ["חביריו", "ומנו", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 4 = ["שבקש", "לבזבז", "יותר", "מחומש"]) ∧
    (exceedsFifth 1 5 = false ∧ exceedsFifth 2 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 8 = ["ואמרי", "לה", "רבי", "ישבב", "ולא", "הניחו", "לו", "חביריו"]) ∧
    ((restrainer y true = true ↔ y = true) ∧ (restrainer y false = true ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MoreThanAFifth
