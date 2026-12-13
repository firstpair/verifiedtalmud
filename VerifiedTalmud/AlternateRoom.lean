import VerifiedTalmud.Catalog

namespace Talmud.AlternateRoom
open Catalog
set_option autoImplicit false

def partition (p : Person) (h : Nat) (r : Prop) := p=«mar-zutra» ∧ (10≤h ∧ ¬r)

theorem alternative (h : Nat) : (partition «mar-zutra» h False ∧ ¬ partition «mar-zutra» h True) ↔ 10≤h := by
  unfold partition at *
  grind

theorem height (h k : Nat) (r : Prop) (x : ¬ partition «mar-zutra» h r) : partition «mar-zutra» (h+k) r ↔ ¬r ∧ 10-h≤k := by
  unfold partition at *
  grind

end Talmud.AlternateRoom
