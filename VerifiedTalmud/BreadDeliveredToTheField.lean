import VerifiedTalmud.Catalog
import VerifiedTalmud.PlaceOfBreadOrSleep
/-! 73a:3. The answer defends Rav’s bread criterion against the field example at 73a:2. For workers sleeping there, count their preferred meal location if bread could be delivered. Compare Shmuel’s lodging criterion. Fix sleeping in the field. The delivery assumption changes the comparison only if the workers currently eat elsewhere. -/
namespace Talmud.BreadDeliveredToTheField
open Catalog

def words : List String := ["התם", "אנן", "סהדי", "דאי", "ממטו", "להו", "ריפתא", "התם", "טפי", "ניחא", "להו"]

abbrev sleeps1650 := Talmud.PlaceOfBreadOrSleep.dwelling
abbrev preferred1650 (eatsHere deliveryPreferred : Bool) := eatsHere || deliveryPreferred
def inPassage (p : Person) : Bool := [«rav»,«shmuel-(amora)»].contains p

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 11 = ["התם", "אנן", "סהדי", "דאי", "ממטו", "להו", "ריפתא", "התם", "טפי", "ניחא", "להו"]) ∧
    (preferred1650 e true = sleeps1650 true e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["דאי", "ממטו", "להו", "ריפתא", "התם", "טפי", "ניחא", "להו"]) ∧
    ((preferred1650 e false ≠ sleeps1650 true e ∧ preferred1650 e true = sleeps1650 true e) ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BreadDeliveredToTheField
