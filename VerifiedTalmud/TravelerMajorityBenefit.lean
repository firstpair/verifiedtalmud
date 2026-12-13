import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 64b:7-8. The account of Rabban Gamliel links traveler majority to permitted benefit after Passover.
MODEL: Count travelers in two classes. In this application test the majority route to permission alone. Let p be applicability of the post-festival benefit rule and g the count in the qualifying class.
-/
namespace Talmud.TravelerMajorityBenefit
open Catalog

def test (v : Person) (p : Prop) (g j : Nat) := v=«rabban-gamliel» ∧ (p ∧ j<g)

theorem criterion (p : Prop) (g j : Nat) (q : test «rabban-gamliel» p g j) :
    2*j<g+j ∧ ¬test «rabban-gamliel» p j g := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (g j x : Nat) (q : test «rabban-gamliel» p g j) :
    test «rabban-gamliel» p g (j+x) ↔ x<g-j := by
  simp [test] at * <;> grind

end Talmud.TravelerMajorityBenefit
