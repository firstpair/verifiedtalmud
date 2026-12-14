import VerifiedTalmud.Catalog

namespace Talmud.RepeatedTenths
open Catalog
set_option autoImplicit false

def measuring (p : Person) (b r n : Nat) (d : Prop) := (p=«rabbi-meir» ∧ ¬d ∨ p=«rabbi-yose-b-chalafta» ∧ d) ∧ n=3*b+2*r

theorem same_work (b r n m : Nat) (d e : Prop) (x : measuring «rabbi-meir» b r n d) (y : measuring «rabbi-yose-b-chalafta» b r m e) : (¬d ∧ e) ∧ n=m := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold measuring at *
  grind

theorem extra (b r n : Nat) (d : Prop) (x : measuring «rabbi-meir» b r n d) (h : r<b) : 2*(b+r)<n ∧ n-(b+r)=2*b+r := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold measuring at *
  grind

end Talmud.RepeatedTenths
