import VerifiedTalmud.Catalog

namespace Talmud.JointCapital
open Catalog
set_option autoImplicit false

def homogeneous (p : Person) (good heavy : Nat) :=
  p = «rav-nachman-b-yaakov» ∧ (good = 0 ∨ heavy = 0)

theorem union (a b c d : Nat)
    (u : homogeneous «rav-nachman-b-yaakov» a b)
    (v : homogeneous «rav-nachman-b-yaakov» c d) :
    homogeneous «rav-nachman-b-yaakov» (a+c) (b+d) ↔
      (a = 0 ∨ d = 0) ∧ (b = 0 ∨ c = 0) := by
  simp only [homogeneous,true_and,Nat.add_eq_zero_iff] at *
  grind

theorem division (a b c d : Nat) (h : homogeneous «rav-nachman-b-yaakov» (a+c) (b+d))
    (equal : a+b = c+d) : a = c ∧ b = d := by
  unfold homogeneous at h
  omega

end Talmud.JointCapital
