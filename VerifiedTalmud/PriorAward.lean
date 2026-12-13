import VerifiedTalmud.Catalog

namespace Talmud.PriorAward
open Catalog
set_option autoImplicit false

def short (p : Person) (e m : Nat) := p=«rabbi-yirmeyah» ∧ (e<m)

theorem gap (e m : Nat) (x : short «rabbi-yirmeyah» e m) : 0<m-e ∧ e+(m-e)=m := by
  unfold short at *
  grind

theorem otherReading (e m k : Nat) (x : short «rabbi-yirmeyah» e m) : (m≤e+k ↔ m-e≤k) ∧ ¬ short «rabbi-yirmeyah» (e+(m-e)) m := by
  unfold short at *
  grind

end Talmud.PriorAward
