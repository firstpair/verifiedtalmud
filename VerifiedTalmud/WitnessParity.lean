import VerifiedTalmud.Catalog

namespace Talmud.WitnessParity
open Catalog
set_option autoImplicit false

def parallel (p : Person) (w i v : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (w ∧ (v ↔ ¬i))

theorem damages (w i v : Prop) (h : parallel «rabbi-shmuel-b-yitzhak» w i v) (x : v) : w ∧ ¬i := by
  unfold parallel at *
  grind

theorem silence (i v : Prop) : ¬parallel «rabbi-shmuel-b-yitzhak» False i v ∧ ¬parallel «rabbi-shmuel-b-yitzhak» False i (¬v) := by
  unfold parallel at *
  grind

end Talmud.WitnessParity
