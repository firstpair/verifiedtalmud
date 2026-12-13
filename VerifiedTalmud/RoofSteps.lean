import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 89a:4-8. Meir limits roof transfers by height difference. Abaye invokes a decree despite the underlying unity of domain.
MODEL: Measure each adjacent pair in whole handbreadths. Test direct height comparisons only, not authorization of a route.
-/
namespace Talmud.RoofSteps
open Catalog

def stepOK (v : Person) (a b : Nat) :=
  v=«rabbi-meir» ∧ max a b-min a b<10

theorem intermediate (a c : Nat) :
    (∃ b, stepOK «rabbi-meir» a b ∧ stepOK «rabbi-meir» b c) ↔ max a c-min a c≤18 := by
  constructor
  · rintro ⟨b,h,k⟩; unfold stepOK at *; omega
  · intro h; exact ⟨(a+c)/2,by simp [stepOK]; omega⟩

theorem nontransitive (a : Nat) :
    stepOK «rabbi-meir» a (a+5) ∧ stepOK «rabbi-meir» (a+5) (a+10) ∧ ¬stepOK «rabbi-meir» a (a+10) := by
  simp [stepOK] <;> omega

end Talmud.RoofSteps
