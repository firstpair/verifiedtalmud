import VerifiedTalmud.Catalog
/-! 46b:10. The first flag says someone bowed to the standing wheat, the second that a change in form removes the status of a worshipped object, the third that the wheat was ground into flour. Wheat no one bowed to is fit for meal offerings in any case. For wheat that was worshipped, fitness depends on whether change applies to a worshipped object and on the grinding having changed it; Rami bar Ḥama leaves the first question open. -/
namespace Talmud.BowingToAStalkOfWheat
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "המשתחוה", "לקמת", "חטים", "מהו", "למנחות", "יש", "שינוי", "בנעבד", "או", "אין", "שינוי", "בנעבד"]

abbrev fitForMealOffering (bowedTo changeRemoves ground : Bool) : Bool := !bowedTo || (changeRemoves && ground)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (c g : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 5 = ["המשתחוה", "לקמת", "חטים", "מהו", "למנחות"]) ∧
    (fitForMealOffering false c g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence (c g : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 9).take 7 = ["יש", "שינוי", "בנעבד", "או", "אין", "שינוי", "בנעבד"]) ∧
    (fitForMealOffering true c g = true ↔ c = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.BowingToAStalkOfWheat
