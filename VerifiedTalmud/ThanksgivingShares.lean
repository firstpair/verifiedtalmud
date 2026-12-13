import VerifiedTalmud.Catalog

namespace Talmud.ThanksgivingShares
open Catalog
set_option autoImplicit false

def select (a b c d : Nat) := (a=1 ∧ b=1 ∧ c=1 ∧ d=1)

theorem reserve (a b c d : Nat) (h : select a b c d) : (10-a)+(10-b)+(10-c)+(10-d)=36 ∧ a+b+c+d=4 := by
  unfold select at *
  grind

theorem substitute (a b c d : Nat) (h : a+b+c+d=4) : select a b c d ↔ 0<a ∧ 0<b ∧ 0<c ∧ 0<d := by
  unfold select at *
  grind

def analogue (p : Person) (d w : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (d ∧ w)

theorem joint (w : Prop) : ¬analogue «rabbi-yishmael-b-elisha» False w ∧ ¬analogue «rabbi-yishmael-b-elisha» True False ∧ analogue «rabbi-yishmael-b-elisha» True True := by
  unfold analogue at *
  grind

theorem independence (d w : Prop) : (¬analogue «rabbi-yishmael-b-elisha» d w ∧ (d ∨ w)) ↔ (d ↔ ¬w) := by
  unfold analogue at *
  grind

end Talmud.ThanksgivingShares
