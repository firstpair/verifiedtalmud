import VerifiedTalmud.Catalog

namespace Talmud.RahabAppeal
open Catalog
set_option autoImplicit false

def appeal (p : Person) (a b : Nat) (r : Prop) := p=«hezekiah» ∧ (2≤a ∧ 1≤b ∧ (r ↔ 2≤a ∧ b≤a))

theorem single (a b : Nat) (r : Prop) (h : appeal «hezekiah» a b r) (q : b=1) : r ∧ b<a ∧ appeal «hezekiah» a (b+1) True := by
  unfold appeal at *
  grind

theorem ceiling (a b : Nat) (r : Prop) (h : appeal «hezekiah» a b r) : (r ∧ ¬appeal «hezekiah» a (b+1) True) ↔ b=a := by
  unfold appeal at *
  grind

end Talmud.RahabAppeal
