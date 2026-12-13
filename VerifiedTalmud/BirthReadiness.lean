import VerifiedTalmud.Catalog

namespace Talmud.BirthReadiness
open Catalog

/- SOURCE: Beitzah 6b:3–5.
MODELING: Classify calves and chicks born on a festival. The permissive baraita is attributed alternatively to Shmuel or Johanan. Leave its attribution unresolved. -/

def allowed (p : Person) (chick : Prop) := ¬chick ∨ p=«shmuel-(amora)» ∨ p=«rabbi-yochanan-b-napacha»

theorem contrast (c : Prop) : (allowed «shmuel-(amora)» c ∧ allowed «rabbi-yochanan-b-napacha» c ∧ ¬allowed rav c) ↔ c := by
  have x : rav ≠ «shmuel-(amora)» := by decide
  have y : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold allowed; grind

theorem same : ∀ c : Prop, allowed «shmuel-(amora)» c ↔ allowed «rabbi-yochanan-b-napacha» c := by
  unfold allowed at *
  grind

end Talmud.BirthReadiness
