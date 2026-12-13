import VerifiedTalmud.Catalog

namespace Talmud.EdibilityLimit
open Catalog
set_option autoImplicit false

def charged (p : Person) (exceptBlood edible : Prop) :=
  exceptBlood ∧ (p = «shimon-bar-yochai» → edible)

theorem gap (b e : Prop) (q : Person) (first : q ≠ «shimon-bar-yochai») :
    charged q b e ∧ ¬charged «shimon-bar-yochai» b e ↔ b ∧ ¬e := by
  unfold charged at *
  grind

theorem combine (a b c d : Prop) :
    (charged «shimon-bar-yochai» a b ∧ charged «shimon-bar-yochai» c d) ↔ charged «shimon-bar-yochai» (a ∧ c) (b ∧ d) := by
  unfold charged at *
  grind

end Talmud.EdibilityLimit
