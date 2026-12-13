import VerifiedTalmud.Catalog

namespace Talmud.SupplementaryProceeds
open Catalog
set_option autoImplicit false

def direct (p : Person) (o b : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (o ∧ ¬b)

theorem decree (o b : Prop) : (o ∧ ¬direct «rabbi-shmuel-b-yitzhak» o b) ↔ o ∧ b := by
  unfold direct at *
  grind

theorem contrast (o b c : Prop) (x : direct «rabbi-shmuel-b-yitzhak» o b) (y : ¬direct «rabbi-shmuel-b-yitzhak» o c) : ¬b ∧ c ∧ o := by
  unfold direct at *
  grind

end Talmud.SupplementaryProceeds
