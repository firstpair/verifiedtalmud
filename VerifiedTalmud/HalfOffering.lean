import VerifiedTalmud.Catalog

namespace Talmud.HalfOffering
open Catalog
set_option autoImplicit false

def pledge (p : Person) (h : Prop) (f c : Nat) := p=«rava» ∧ ((h ∧ f=2*c) ∨ (¬h ∧ c=f))

theorem separation (f x y : Nat) (a : pledge «rava» True f x) (b : pledge «rava» False f y) : y=x+x ∧ (x=y ↔ f=0) := by
  unfold pledge at *
  grind

theorem combine (f x y z : Nat) (a : pledge «rava» True f x) (b : pledge «rava» True f y) (c : pledge «rava» False f z) : x+y=z ∧ x=y := by
  unfold pledge at *
  grind

end Talmud.HalfOffering
