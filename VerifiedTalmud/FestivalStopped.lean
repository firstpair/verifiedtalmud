import VerifiedTalmud.Catalog

namespace Talmud.FestivalStopped
open Catalog

/- SOURCE: Chagigah 8b:11–15.
MODELING: Abba reconciles the ten-offering case using express intent. The discussion additionally requires enough time and diners before inferring deliberate cessation from silence. -/

def stop (r p : Person) (explicit time diners : Prop) := r=«rabbi-abba» ∧ p=«rabbi-yochanan-b-napacha» ∧ ¬explicit ∧ time ∧ diners

theorem intent (t d : Prop) : stop «rabbi-abba» «rabbi-yochanan-b-napacha» False t d ∧ ¬stop «rabbi-abba» «rabbi-yochanan-b-napacha» True t d ↔ t ∧ d := by
  unfold stop at *
  grind

theorem why (t d : Prop) : ¬stop «rabbi-abba» «rabbi-yochanan-b-napacha» False t d ↔ ¬t ∨ ¬d := by
  unfold stop at *
  grind

end Talmud.FestivalStopped
