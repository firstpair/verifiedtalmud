import VerifiedTalmud.Catalog
/-! 22b:3–4. The flags record that he wished to do so and that he refrained, as the other leader with him would have had to join. A true flag selects the first version. The two versions exchange the same two sages. -/
namespace Talmud.GreatOfTheGeneration
open Catalog

def paragraph3 : List String := ["ומעשה", "בגדול", "הדור", "אחד", "שמת", "אביו", "וביקש", "לחלוץ", "וביקש", "גדול", "הדור", "אחר", "שעמו", "לחלוץ", "ונמנע", "ולא", "חלץ"]
def paragraph4 : List String := ["אמר", "אביי", "גדול", "הדור", "רבי", "גדול", "הדור", "שעמו", "ר'", "יעקב", "בר", "אחא", "ואיכא", "דאמרי", "גדול", "הדור", "ר'", "יעקב", "בר", "אחא", "גדול", "הדור", "שעמו", "רבי"]

def words : List String := paragraph3 ++ paragraph4
abbrev bared (wished refrained : Bool) := wished && !refrained
abbrev greatOne (firstVersion : Bool) : Person := if firstVersion then «rabi» else «rabbi-yaakov-b-acha»
abbrev companion (firstVersion : Bool) : Person := if firstVersion then «rabbi-yaakov-b-acha» else «rabi»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 2 = ["אמר", "אביי"]) else
  if p = «rabi» then decide ((words.drop 19).take 3 = ["גדול", "הדור", "רבי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 26).take 3 = ["יעקב", "בר", "אחא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 8).take 9 = ["וביקש", "גדול", "הדור", "אחר", "שעמו", "לחלוץ", "ונמנע", "ולא", "חלץ"]) ∧
    (bared w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 29).take 4 = ["ואיכא", "דאמרי", "גדול", "הדור"]) ∧
    (greatOne v ≠ companion v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GreatOfTheGeneration
