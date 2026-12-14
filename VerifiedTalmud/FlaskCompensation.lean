import VerifiedTalmud.Catalog

namespace Talmud.FlaskCompensation
open Catalog
set_option autoImplicit false

def award (p : Person) (i f n : Nat) (e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬e ∧ n=i ∨ e ∧ n=i+f)

theorem extra (i f n : Nat) (e : Prop) (x : award «rabbi-yochanan-b-napacha» i f n e) (y : n>i) : e ∧ n-i=f ∧ 0<f := by
  unfold award at *
  grind

theorem invariant (i f a b : Nat) (x : award «rabbi-yochanan-b-napacha» i f a False) (y : award «rabbi-yochanan-b-napacha» i f b False) : a=b ∧ a+f=b+f := by
  unfold award at *
  grind

end Talmud.FlaskCompensation
