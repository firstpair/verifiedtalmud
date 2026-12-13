import VerifiedTalmud.Catalog

namespace Talmud.DewIntent
open Catalog

/- SOURCE: Chullin 13a:4–6.
MODELING: For dew falling on produce use the minor’s observable turning as evidence, contrasting unexpressed intention. Assume competent intent for the comparison adult. -/

def counts (p : Person) (adult intended turned : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (turned ∨ (adult ∧ intended))

theorem gap (i t : Prop) : counts «rabbi-yochanan-b-napacha» True i t ∧ ¬counts «rabbi-yochanan-b-napacha» False i t ↔ i ∧ ¬t := by
  unfold counts at *
  grind

theorem action (a i : Prop) : counts «rabbi-yochanan-b-napacha» a i True ∧ ¬counts «rabbi-yochanan-b-napacha» a i False ↔ ¬a ∨ ¬i := by
  unfold counts at *
  grind

end Talmud.DewIntent
