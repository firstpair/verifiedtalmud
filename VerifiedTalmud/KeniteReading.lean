import VerifiedTalmud.Catalog

namespace Talmud.KeniteReading
open Catalog
set_option autoImplicit false

def bring (p : Person) (k b d : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (b ∧ (k → d))

theorem kenite (k b d : Prop) (x : bring «rabbi-shmuel-b-yitzhak» k b d) (y : ¬d) : b ∧ ¬k ∧ ¬bring «rabbi-shmuel-b-yitzhak» True b d := by
  unfold bring at *
  grind

theorem scope (k b : Prop) : (bring «rabbi-shmuel-b-yitzhak» k b True ∧ bring «rabbi-shmuel-b-yitzhak» k b False) ↔ b ∧ ¬k := by
  unfold bring at *
  grind

end Talmud.KeniteReading
