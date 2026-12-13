import VerifiedTalmud.Catalog

namespace Talmud.VitiatedDebt
open Catalog
set_option autoImplicit false

def recover (p : Person) (f a t : Nat) (o : Prop) := p=«rav-pappa» ∧ (a<f ∧ o ∧ a+t=f)

theorem remainder (f a t : Nat) (o : Prop) (h : recover «rav-pappa» f a t o) : t>0 ∧ t=f-a := by
  unfold recover at *
  grind

theorem monotone (f a b t u : Nat) (h : recover «rav-pappa» f a t True) (k : recover «rav-pappa» f b u True) : t<u ↔ b<a := by
  unfold recover at *
  grind

end Talmud.VitiatedDebt
