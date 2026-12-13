import VerifiedTalmud.Catalog

namespace Talmud.SanctaFire
open Catalog
set_option autoImplicit false

def fat (p : Person) (c n s : Prop) := p=«nahum-hamedi» ∧ ((n ↔ c) ∧ ¬s)

theorem test (c n s : Prop) (x : fat «nahum-hamedi» c n s) : ((n ↔ s) ↔ ¬c) ∧ (n → ¬s) := by
  unfold fat at *
  grind

theorem change (c n s : Prop) (x : fat «nahum-hamedi» c n s) : fat «nahum-hamedi» (¬c) (¬n) s ∧ ¬fat «nahum-hamedi» (¬c) n s := by
  unfold fat at *
  grind

end Talmud.SanctaFire
