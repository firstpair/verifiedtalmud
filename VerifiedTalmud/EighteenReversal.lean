import VerifiedTalmud.Catalog

namespace Talmud.EighteenReversal
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:4:17.
MODELING: Compare the two transmissions of Samuel about abolishing decrees, before the specific oil objection. Greater requires both wisdom and number. -/

def early (p : Person) (inside : Prop) (wiser : Prop) (larger : Prop) := p=«shmuel-(amora)» ∧ (¬inside ∨ (wiser ∧ larger))

def later (p : Person) (inside : Prop) (wiser : Prop) (larger : Prop) := p=«shmuel-(amora)» ∧ ¬inside ∧ wiser ∧ larger

theorem divergence (inside : Prop) (wiser : Prop) (larger : Prop) : early «shmuel-(amora)» inside wiser larger ∧ ¬later «shmuel-(amora)» inside wiser larger ↔ (inside ↔ (wiser ∧ larger)) := by
  unfold early later at *
  grind

theorem commonPermission (inside : Prop) (wiser : Prop) (larger : Prop) : later «shmuel-(amora)» inside wiser larger → early «shmuel-(amora)» inside wiser larger := by
  unfold early later at *
  grind

end Talmud.EighteenReversal
