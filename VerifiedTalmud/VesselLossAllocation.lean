import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 74a:7-9. Rava distinguishes property losses caused by the pursued party from those caused by the rescuer.
MODEL: Count only losses to the pursuer and to unrelated owners. Assess the amount borne by the actor under these exemptions.
-/
namespace Talmud.VesselLossAllocation
open Catalog

def test (v : Person) (rescuer : Prop) (pursuer other due : Nat) := v=«rava» ∧ ((rescuer ∧ due=0) ∨ (¬rescuer ∧ due=other)) ∧ due≤pursuer+other

theorem criterion (p o a b : Nat) (h : test «rava» True p o a) (k : test «rava» False p o b) :
    b-a=o ∧ (a=b ↔ o=0) := by
  simp [test] at * <;> grind

theorem boundary (p o a b : Nat) (h : test «rava» True p o a) (k : test «rava» False p o b) :
    (p+o-a)-(p+o-b)=o ∧ p+o-b=p := by
  simp [test] at * <;> grind

end Talmud.VesselLossAllocation
