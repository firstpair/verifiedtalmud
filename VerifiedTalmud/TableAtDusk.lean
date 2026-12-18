import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:15–16. Map transmitted versions to the settings Rabbah supplies. This pairs reports, not an exhaustive rule of eligibility. -/
namespace Talmud.TableAtDusk
open Catalog

inductive Purpose where | courtyard | alley deriving DecidableEq
def version (p q : Person) (house : Bool) : Option Purpose :=
  if p = «shmuel-(amora)» ∧ q = «rabbah-b-nachmani» then some (if house then .courtyard else .alley) else none
def attribution15 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "בני", "חבורה", "שהיו", "מסובין", "וקדש", "עליהן", "היום", "פת", "שעל", "השלחן", "סומכין", "עליהן", "משום", "עירוב", "ואמרי", "לה", "משום", "שיתוף"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem matchBoth : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (version «shmuel-(amora)» «rabbah-b-nachmani» true = some .courtyard ∧ version «shmuel-(amora)» «rabbah-b-nachmani» false = some .alley) := by
  refine ⟨by decide, ?_⟩
  decide
theorem determine (x y : Bool) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (version «shmuel-(amora)» «rabbah-b-nachmani» x = version «shmuel-(amora)» «rabbah-b-nachmani» y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TableAtDusk
