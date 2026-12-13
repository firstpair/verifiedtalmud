import VerifiedTalmud.Catalog

namespace Talmud.EqualThirds
open Catalog
set_option autoImplicit false

/- Three gains expressed on a common scale. Compare equal division with
   a proportional gain of k units per unit contributed. -/
def allocation (p : Person) (a b c k x y z : Nat) :=
  (p = «rabbi-elazar-b-pedat» ∧ x = y ∧ y = z ∧ x+y+z = k*(a+b+c)) ∨
  (p = «rav-zera» ∧ x = k*a ∧ y = k*b ∧ z = k*c)

theorem overlap (a b c k : Nat) (hk : 0 < k) :
    (∃ x y z, allocation «rabbi-elazar-b-pedat» a b c k x y z ∧
      allocation «rav-zera» a b c k x y z) ↔ a = b ∧ b = c := by
  have h : «rabbi-elazar-b-pedat» ≠ «rav-zera» := by decide
  constructor
  · rintro ⟨x,y,z,he,hz⟩
    simp [allocation,h,Ne.symm h] at he hz
    exact ⟨Nat.mul_left_cancel hk (hz.1.symm.trans (he.1.trans hz.2.1)),
      Nat.mul_left_cancel hk (hz.2.1.symm.trans (he.2.1.trans hz.2.2))⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,.inl ⟨rfl,rfl,rfl,by simp [Nat.mul_add]⟩,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

theorem zero_gain (a b c : Nat) :
    allocation «rabbi-elazar-b-pedat» a b c 0 0 0 0 ∧
    allocation «rav-zera» a b c 0 0 0 0 := by simp [allocation]

end Talmud.EqualThirds
