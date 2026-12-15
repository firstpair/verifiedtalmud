import VerifiedTalmud.Catalog
/-! 11b:9–11. Spreading the hide before tramplers is permitted on the Festival, since the end was permitted for the sake of the beginning; on the eve of the Festival it is not. The first flag marks the Temple, the second a priest fit for the service. Replacing the bandage was permitted for one fit for the service, not for a priest who cannot serve, and not outside the Temple. -/
namespace Talmud.PermittedTheEndBecauseOfTheBeginning
open Catalog

def paragraph9 : List String := ["עור", "לפני", "הדורסן", "תנינא", "מהו", "דתימא", "טעמייהו", "דבית", "הלל", "משום", "דחזי", "למזגא", "עלייהו", "ואפילו", "מערב", "יום", "טוב", "נמי", "קמ\"ל", "התירו", "סופן", "משום", "תחלתן", "דיום", "טוב", "אין", "דערב", "יום", "טוב", "לא"]
def paragraph10 : List String := ["תריסי", "חנויות", "נמי", "תנינא", "[ובית", "הלל", "מתירין", "אף", "להחזיר]", "מהו", "דתימא", "טעמייהו", "דבית", "הלל", "משום", "דאין", "בנין", "בכלים", "ואין", "סתירה", "בכלים", "ואפילו", "דבתים", "נמי", "קמ\"ל", "התירו", "סופן", "משום", "תחלתן", "דחנויות", "אין", "דבתים", "לא"]
def paragraph11 : List String := ["חזרת", "רטיה", "במקדש", "נמי", "תנינא", "מחזירין", "רטיה", "במקדש", "אבל", "לא", "במדינה", "מהו", "דתימא", "טעמא", "מאי", "משום", "דאין", "שבות", "במקדש", "אפילו", "כהן", "דלאו", "בר", "עבודה", "הוא", "קמ\"ל", "התירו", "סופן", "משום", "תחלתן", "דבר", "עבודה", "אין", "דלאו", "בר", "עבודה", "לא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev hideSpread (yomTov : Bool) : Bool := yomTov
abbrev bandageReplaced (inTemple fitForService : Bool) : Bool := inTemple && fitForService

theorem textualCase  :
    ((words.drop 19).take 11 = ["התירו", "סופן", "משום", "תחלתן", "דיום", "טוב", "אין", "דערב", "יום", "טוב", "לא"]) ∧
    (hideSpread true = true ∧ hideSpread false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 93).take 7 = ["דבר", "עבודה", "אין", "דלאו", "בר", "עבודה", "לא"]) ∧
    (bandageReplaced true f = f ∧ bandageReplaced false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PermittedTheEndBecauseOfTheBeginning
