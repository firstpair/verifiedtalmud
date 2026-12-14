import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 43b:14. The palm-height method compares a known observer’s height and shadow with the palm’s shadow.
MODEL: Assume simultaneous parallel light and exact integral proportions. Require a positive reference shadow and express proportionality by cross multiplication.
-/
namespace Talmud.PalmShadowScale
open Catalog

def test (h s t p : Nat) := 0<s ∧ s*p=h*t

theorem criterion (h s t p q : Nat) (a : test h s t p) (b : test h s t q) :
    p=q := by
  apply Nat.eq_of_mul_eq_mul_left a.1
  exact a.2.trans b.2.symm

theorem boundary (h s t p k : Nat) (a : test h s t p) :
    test h s (t*k) (p*k) := by
  exact ⟨a.1,by rw [← Nat.mul_assoc,a.2,Nat.mul_assoc]⟩

end Talmud.PalmShadowScale
