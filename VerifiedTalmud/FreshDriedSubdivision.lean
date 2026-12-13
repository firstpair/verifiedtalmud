import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:2:2. The fresh and dried grape argument parallels Rabbi Ila’s reading of the two millstones.
MODEL: Identify הילא with the Jerusalem Ila spelling. Treat the two items as independently countable once apiece, comparing with a single umbrella count. This is the cited structural analogy.
-/
namespace Talmud.FreshDriedSubdivision
open Catalog

def test (v : Person) (a b : Prop) (x y : Nat) := v=«rabbi-ila-jerusalem» ∧ (((a ∧ b ∧ x=2) ∨ (¬(a ↔ b) ∧ x=1) ∨ (¬a ∧ ¬b ∧ x=0)) ∧ ((a ∨ b) ∧ y=1 ∨ ¬a ∧ ¬b ∧ y=0))

theorem criterion (a b : Prop) (x y : Nat) (q : test «rabbi-ila-jerusalem» a b x y) :
    (x≠y ↔ a ∧ b) ∧ x≤y+1 := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (x y : Nat) (q : test «rabbi-ila-jerusalem» a b x y) :
    (x=2*y ↔ (a ↔ b)) ∧ (0<x ↔ y=1) := by
  simp [test] at * <;> grind

end Talmud.FreshDriedSubdivision
