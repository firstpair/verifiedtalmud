import VerifiedTalmud.Catalog
/-! 30b:16. The flag says whether they are suspected. Until it is disqualified. -/
namespace Talmud.PresumptionOfTheHaversHousehold
open Catalog

def words : List String := ["תנו", "רבנן", "חבר", "שמת", "אשתו", "ובניו", "ובני", "ביתו", "הרי", "הן", "בחזקתן", "עד", "שיחשדו", "וכן", "חצר", "שמוכרין", "בה", "תכלת", "הרי", "היא", "בחזקתה", "עד", "שתיפסל:"]

abbrev presumed2268 (suspected : Bool) := !suspected

theorem textualCase  :
    ((words.drop 2).take 11 = ["חבר", "שמת", "אשתו", "ובניו", "ובני", "ביתו", "הרי", "הן", "בחזקתן", "עד", "שיחשדו"]) ∧
    (presumed2268 false = true ∧ presumed2268 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 10 = ["וכן", "חצר", "שמוכרין", "בה", "תכלת", "הרי", "היא", "בחזקתה", "עד", "שתיפסל:"]) ∧
    (presumed2268 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionOfTheHaversHousehold
