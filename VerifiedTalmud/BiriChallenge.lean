import VerifiedTalmud.Catalog

namespace Talmud.BiriChallenge
open Catalog
set_option autoImplicit false

def disputed (p : Person) (n : Nat) (f : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (n≤7 ∧ (n>0 → f))

theorem defeat (n : Nat) (x : disputed «rabbi-yehudah-b-ilai» n False) : n=0 := by
  unfold disputed at *
  grind

theorem evidence : disputed «rabbi-yehudah-b-ilai» 0 False ∧ disputed «rabbi-yehudah-b-ilai» 1 True ∧ ¬disputed «rabbi-yehudah-b-ilai» 1 False := by
  unfold disputed at *
  grind

end Talmud.BiriChallenge
