import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 79b:8. Rava transmits Rav Nahman’s allowance for continued use through exhaustion of the specified property.
MODEL: Assume a finite service reserve x and two nonoverlapping uses a and b charged against it. Test whether any reserve remains after both. This tracks exhaustion rather than the legality of physical destruction.
-/
namespace Talmud.HusbandUseExhaustion
open Catalog

def test (v w : Person) (x a b : Nat) := v=«rava» ∧ w=«rav-nachman-b-yaakov» ∧ (0<x-a-b)

theorem criterion (x a b : Nat) :
    (test «rava» «rav-nachman-b-yaakov» x a b ↔ a+b<x) ∧ (test «rava» «rav-nachman-b-yaakov» x a b ↔ test «rava» «rav-nachman-b-yaakov» x b a) := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> omega

theorem boundary (x a b : Nat) (h : test «rava» «rav-nachman-b-yaakov» x a 0) :
    ¬test «rava» «rav-nachman-b-yaakov» x a b ∧ test «rava» «rav-nachman-b-yaakov» x a (b-1) ↔ b=x-a := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> omega

end Talmud.HusbandUseExhaustion
