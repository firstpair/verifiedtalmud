import VerifiedTalmud.Catalog

namespace Talmud.ClaimStipulation
open Catalog
set_option autoImplicit false

def dispute (p : Person) (a b : Nat) (c : Prop) := p=«rabbi-yirmeyah» ∧ ((a=200 ∨ a=0) ∧ (b=200 ∨ b=0) ∧ (c ↔ a≠b))

theorem difference (a b : Nat) (c : Prop) (x : dispute «rabbi-yirmeyah» a b c) (h : c) : a+b=200 ∧ (a-b=200 ∨ b-a=200) := by
  unfold dispute at *
  grind

theorem mediate (a b k : Nat) (c : Prop) (x : dispute «rabbi-yirmeyah» a b c) (h : a<k) (q : k<b) : c ∧ ¬dispute «rabbi-yirmeyah» a k c ∧ ¬dispute «rabbi-yirmeyah» k b c := by
  unfold dispute at *
  grind

end Talmud.ClaimStipulation
