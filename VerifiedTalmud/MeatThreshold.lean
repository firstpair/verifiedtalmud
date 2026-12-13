import VerifiedTalmud.Catalog

namespace Talmud.MeatThreshold
open Catalog
set_option autoImplicit false

def measure (p : Person) (m l : Nat) (b : Prop) := p=«rav» ∧ ((b → 2≤m+l) ∧ (¬b → 2≤m))

theorem half (b : Prop) : measure «rav» 1 1 b ↔ b := by
  unfold measure at *
  grind

theorem gap (m l : Nat) : measure «rav» m l True ∧ ¬measure «rav» m l False ↔ m<2 ∧ 2-m≤l := by
  unfold measure at *
  grind

end Talmud.MeatThreshold
