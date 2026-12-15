import VerifiedTalmud.Catalog
/-! 67a:1. The child is a mamzer: it follows the flawed parent. Rabbi Yosei here is the Tanna. For Rabbi Yehuda a convert may not marry a mamzeret: the betrothal is valid but a transgression; the flags mark his view and such a marriage. -/
namespace Talmud.ConvertWhoMarriedAMamzeret
open Catalog

def words : List String := ["גר", "שנשא", "ממזרת", "דיש", "קידושין", "ואין", "עבירה", "הולד", "הולך", "אחר", "הפגום", "דתניא", "גר", "שנשא", "ממזרת", "הולד", "ממזר", "דברי", "רבי", "יוסי", "אמר", "ליה", "מי", "סברת", "מתני'", "ר'", "יוסי", "היא", "מתניתין", "ר'", "יהודה", "היא", "דאמר", "גר", "לא", "ישא", "ממזרת", "ויש", "קידושין", "ויש", "עבירה", "הולד", "הולך", "אחר", "הפגום"]

abbrev transgression (yehudaView convertMarriesMamzeret : Bool) : Bool := yehudaView && convertMarriesMamzeret
abbrev childStatus (convertFather mamzerMother : Bool) : String := if mamzerMother then "mamzer" else if convertFather then "fit convert lineage" else "fit"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 3 = ["דברי", "רבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 3 = ["ר'", "יהודה", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 5 = ["גר", "שנשא", "ממזרת", "הולד", "ממזר"]) ∧
    (childStatus true true = "mamzer" ∧ childStatus true false ≠ "mamzer") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 5 = ["דאמר", "גר", "לא", "ישא", "ממזרת"]) ∧
    (transgression true true = true ∧ transgression false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConvertWhoMarriedAMamzeret
