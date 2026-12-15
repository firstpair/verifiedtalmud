import VerifiedTalmud.Catalog
/-! 34b:18. The Tosefta’s tanna (ר״א, left unnamed since Eliezer or Elazar is not settled): lost in town, the eruv stands; in the field, it does not. On a Festival the place of the loss would make no difference, so the distinction shows the case is Shabbat. -/
namespace Talmud.KeyLostInTownOrField
open Catalog

def words : List String := ["אי", "הכי", "היינו", "דקתני", "עלה", "ר\"א", "אומר", "אם", "בעיר", "אבד", "עירובו", "עירוב", "ואם", "בשדה", "אבד", "אין", "עירובו", "עירוב", "ואי", "ביום", "טוב", "מה", "לי", "עיר", "מה", "לי", "שדה"]

abbrev eruvValid (inTown festival : Bool) : Bool := inTown || festival

theorem textualCase  :
    ((words.drop 7).take 5 = ["אם", "בעיר", "אבד", "עירובו", "עירוב"]) ∧
    (eruvValid true false = true ∧ eruvValid false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 9 = ["ואי", "ביום", "טוב", "מה", "לי", "עיר", "מה", "לי", "שדה"]) ∧
    (eruvValid true true = eruvValid false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeyLostInTownOrField
