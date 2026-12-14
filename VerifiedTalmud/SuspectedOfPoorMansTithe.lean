import VerifiedTalmud.Catalog
/-! 84b:3–4. The first flag says he could renounce his property; the second that he would actually do so and take the tithe himself. Then he loses nothing by separating it and is not suspected. People do not actually renounce their property, for fear another will acquire it; without the renunciation the separation is a loss and they are suspected. -/
namespace Talmud.SuspectedOfPoorMansTithe
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "אביי", "דכ\"ע", "ספקו", "טובל", "ור'", "אליעזר", "ורבנן", "בהא", "קמיפלגי", "רבי", "אליעזר", "סבר", "לא", "נחשדו", "עמי", "הארץ", "על", "מעשר", "עני", "כיון", "דאילו", "מפקר", "נכסיה", "והוי", "עני", "ושקל", "ליה", "הוא", "לית", "ליה", "פסידא"]
def paragraph4 : List String := ["ורבנן", "סברי", "נכסיה", "לא", "מפקר", "איניש", "דמירתת", "דלמא", "זכי", "בהו", "איניש", "אחרינא", "הלכך", "נחשדו"]

def words : List String := paragraph3 ++ paragraph4
abbrev suspected (canRenounce actuallyRenounces : Bool) : Bool := !(canRenounce && actuallyRenounces)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 3 = ["רבי", "אליעזר", "סבר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 19 = ["לא", "נחשדו", "עמי", "הארץ", "על", "מעשר", "עני", "כיון", "דאילו", "מפקר", "נכסיה", "והוי", "עני", "ושקל", "ליה", "הוא", "לית", "ליה", "פסידא"]) ∧
    (suspected true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 4 = ["נכסיה", "לא", "מפקר", "איניש"]) ∧
    (suspected c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SuspectedOfPoorMansTithe
