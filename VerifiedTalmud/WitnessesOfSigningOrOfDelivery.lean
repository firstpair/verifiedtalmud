import VerifiedTalmud.Catalog
/-! 94b:5. The flags mark Rabbi Meir’s view and that this claimant received delivery. The baraita gives the field to the one who received it, which fits only the view that delivery witnesses effect the deed. Rabbi Meir holds that the witnesses to the signing effect the deed, so the one for whom it was written would acquire, not the one who received it. -/
namespace Talmud.WitnessesOfSigningOrOfDelivery
open Catalog

def words : List String := ["אי", "ר\"מ", "אימא", "סיפא", "כתב", "לאחד", "ומסר", "לאחר", "זה", "שמסר", "לו", "קנה", "ואי", "רבי", "מאיר", "אמאי", "קנה", "האמר", "עדי", "חתימה", "כרתי"]

abbrev acquires (meirsView receivedDelivery : Bool) : Bool := if meirsView then !receivedDelivery else receivedDelivery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 4 = ["ואי", "רבי", "מאיר", "אמאי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 8 = ["כתב", "לאחד", "ומסר", "לאחר", "זה", "שמסר", "לו", "קנה"]) ∧
    (acquires false true = true ∧ acquires false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 4 = ["האמר", "עדי", "חתימה", "כרתי"]) ∧
    (acquires true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WitnessesOfSigningOrOfDelivery
