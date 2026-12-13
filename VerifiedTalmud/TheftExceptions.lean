import VerifiedTalmud.Catalog

namespace Talmud.TheftExceptions
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (n q f : Nat) (e : Prop) := p=«shimon-bar-yochai» ∧ ((q=4 ∨ q=5) ∧ (e → f=0) ∧ (¬e → f=q*n))

theorem scope (n q f : Nat) (e : Prop) (x : exceptional «shimon-bar-yochai» n q f e) (h : 0<n) : (f=0 ↔ e) ∧ (f>n ↔ ¬e) := by
  unfold exceptional at *
  grind

theorem species (n f : Nat) (e : Prop) : (exceptional «shimon-bar-yochai» n 4 f e ∧ exceptional «shimon-bar-yochai» n 5 f e) ↔ (e ∨ n=0) ∧ f=0 := by
  unfold exceptional at *
  grind

end Talmud.TheftExceptions
