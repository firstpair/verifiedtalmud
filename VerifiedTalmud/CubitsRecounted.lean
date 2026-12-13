import VerifiedTalmud.Catalog

namespace Talmud.CubitsRecounted
open Catalog

/- SOURCE: Eruvin 52b:6–12.
MODELING: Whole cubits outside. Distinguish standing in the next cubit from the number already traversed. Exclude exact measurement from the ordinary allowance. -/

def enter (p : Person) (measured : Prop) (standing : Nat) :=
  p = Person.eliezer ∧ ¬ measured ∧ 0 < standing ∧ standing ≤ 2

theorem convention (n : Nat) :
    enter Person.eliezer False (n+1) ↔ n ≤ 1 := by
  simp [enter]
  <;> omega

theorem discrepancy (n : Nat) (pos : 0 < n) :
    (enter Person.eliezer False n ∧ ¬ enter Person.eliezer False (n+1)) ↔ n = 2 := by
  simp [enter]
  <;> omega

theorem measurement (n : Nat) (pos : 0 < n) :
    (enter Person.eliezer False n ∧ ¬ enter Person.eliezer True n) ↔ n ≤ 2 := by
  simp [enter,pos]

end Talmud.CubitsRecounted
