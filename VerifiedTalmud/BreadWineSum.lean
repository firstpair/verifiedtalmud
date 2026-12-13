import VerifiedTalmud.Catalog

namespace Talmud.BreadWineSum
open Catalog
set_option autoImplicit false

def enough (p : Person) (bread wine unit : Nat) :=
  p = «rabbi-akiva» ∧ unit ≤ bread + wine

theorem gap (b w u : Nat) :
    enough «rabbi-akiva» b w u ∧ w < u ↔ w < u ∧ u-w ≤ b := by
  unfold enough at *
  grind

theorem lastUnit (b w u : Nat) :
    (¬enough «rabbi-akiva» b w u ∧ enough «rabbi-akiva» (b+1) w u) ↔ b+w+1=u := by
  unfold enough at *
  grind

end Talmud.BreadWineSum
