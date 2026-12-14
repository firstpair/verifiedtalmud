import VerifiedTalmud.Catalog
/-! 49a:3. The flags record walking together and exchanging words of Torah. The author of the saying has no catalog entry and is not named in the theorem. The inference is drawn from the verse about Elijah and Elisha, who were speaking. -/
namespace Talmud.ScholarsWalkingSilent
open Catalog

def words : List String := ["ואמר", "ר'", "אילעא", "בר", "יברכיה", "שני", "תלמידי", "חכמים", "המהלכין", "בדרך", "ואין", "ביניהן", "דברי", "תורה", "ראוין", "לישרף", "באש", "שנאמר", "(מלכים", "ב", "ב,", "יא)", "ויהי", "המה", "הולכים", "הלוך", "ודבר", "והנה", "רכב", "אש", "וגו'", "טעמא", "דאיכא", "דיבור", "הא", "ליכא", "דיבור", "ראוין", "לישרף"]

abbrev deserving (walking words : Bool) := walking && !words

theorem textualCase (w t : Bool) :
    ((words.drop 8).take 9 = ["המהלכין", "בדרך", "ואין", "ביניהן", "דברי", "תורה", "ראוין", "לישרף", "באש"]) ∧
    (deserving w t = true ↔ w = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (w : Bool) :
    ((words.drop 31).take 8 = ["טעמא", "דאיכא", "דיבור", "הא", "ליכא", "דיבור", "ראוין", "לישרף"]) ∧
    (deserving w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ScholarsWalkingSilent
