import VerifiedTalmud.Catalog

namespace Talmud.WoodenSandalReading
open Catalog

/- SOURCE: Shabbat 66a:9–10.
MODELING: Use Samuel's attribution as a bridge from wooden sandal validity to Meir's permissive reading for the prosthesis. Test the rejected reversal. -/

def bridge (p : Person) (woodenValid : Prop) (meirAllows : Prop) := p=«shmuel-(amora)» ∧ (woodenValid → meirAllows)

def reverseReading (p : Person) (meirAllows : Prop) := p=«rabbi-meir» ∧ ¬meirAllows

theorem pressureToReverse (woodenValid : Prop) (meirAllows : Prop) : bridge «shmuel-(amora)» woodenValid meirAllows → reverseReading «rabbi-meir» meirAllows → ¬woodenValid := by
  unfold bridge reverseReading at *
  grind

theorem necessityOfTheWitness (woodenValid : Prop) : ¬woodenValid → bridge «shmuel-(amora)» woodenValid True ∧ bridge «shmuel-(amora)» woodenValid False := by
  unfold bridge at *
  grind

end Talmud.WoodenSandalReading
