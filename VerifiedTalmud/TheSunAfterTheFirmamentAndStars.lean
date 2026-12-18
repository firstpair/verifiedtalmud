import VerifiedTalmud.Catalog
import VerifiedTalmud.TheFirmamentAndTheCharityCollectors
/-! 8b:15. Use 8b:13–14 for the judge, collectors and teachers in that order. Append Ravina’s answer about the sages. The first reading assigns stars to collectors, the second groups them with the judge. The change in classification of the earlier groups does not affect the image from Judges used for the sages. The unmentioned teacher slot represents silence in the first reading. -/
namespace Talmud.TheSunAfterTheFirmamentAndStars
open Catalog

def words : List String := ["ורבנן", "מאי", "אמר", "רבינא", "(שופטים", "ה,", "לא)", "ואוהביו", "כצאת", "השמש", "בגבורתו"]

abbrev images1504 (second : Bool) : List String := if second then ["firmament","firmament","stars","sun"] else ["firmament","stars","unmentioned","sun"]

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 2 = ["ורבנן", "מאי"] ∧
     (words.drop 7).take 4 = ["ואוהביו", "כצאת", "השמש", "בגבורתו"]) ∧
    (Talmud.TheFirmamentAndTheCharityCollectors.collectors143 = ["אלו","גבאי","צדקה"] ∧ (images1504 false)[1]? = some "stars" ∧ (images1504 true)[1]? = (images1504 true)[0]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 9 = ["אמר", "רבינא", "(שופטים", "ה,", "לא)", "ואוהביו", "כצאת", "השמש", "בגבורתו"]) ∧
    ((images1504 b)[3]? = some "sun" ∧ "sun" ∉ (images1504 b).take 3) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheSunAfterTheFirmamentAndStars
