import VerifiedTalmud.Catalog

namespace Talmud.TreasuryContinuity
open Catalog
set_option autoImplicit false

def collection (p : Person) (n s : Nat) (v : Prop) := p=«rav-pappa» ∧ (s<n ∧ 0<s ∧ v)

theorem strict (n s : Nat) (v : Prop) (x : collection «rav-pappa» n s v) : 0<n-s ∧ ¬(v → n=s) ∧ s+(n-s)=n := by
  unfold collection at *
  grind

theorem minimum (n s k : Nat) (v : Prop) (x : collection «rav-pappa» n s v) (rule : v → k≤s) : k+(n-s)≤n ∧ k<n ∧ ¬(n≤k) := by
  unfold collection at *
  grind

end Talmud.TreasuryContinuity
