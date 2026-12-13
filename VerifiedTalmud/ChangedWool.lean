import VerifiedTalmud.Catalog

namespace Talmud.ChangedWool
open Catalog
set_option autoImplicit false

def settle (p : Person) (c : Prop) (t _u v : Nat) := p=«rabbah-b-nachmani» ∧ c ∧ v=t

theorem separate (c : Prop) (t u v : Nat) (h : settle «rabbah-b-nachmani» c t u v) : (v=u ↔ t=u) ∧ settle «rabbah-b-nachmani» c t (u+1) v := by
  unfold settle at *
  grind

theorem pool (a b c d e f : Nat) (h : settle «rabbah-b-nachmani» True a b c) (k : settle «rabbah-b-nachmani» True d e f) : settle «rabbah-b-nachmani» True (a+d) (b+e) (c+f) := by
  unfold settle at *
  grind

end Talmud.ChangedWool
