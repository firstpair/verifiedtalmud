import VerifiedTalmud.Catalog

namespace Talmud.SilkFringes
open Catalog
set_option autoImplicit false

def compatible (p : Person) (t r m : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬t ∧ (m → t) ∧ (r ∨ t)

theorem infer (t r m : Prop) (a : compatible «rav-nachman-b-yaakov» t r m) : r ∧ ¬m := by
  unfold compatible at *
  grind

theorem counter (t r : Prop) : compatible «rav-nachman-b-yaakov» t r False ∧ ¬compatible «rav-nachman-b-yaakov» t r True ↔ ¬t ∧ r := by
  unfold compatible at *
  grind

end Talmud.SilkFringes
