import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 100a:2-6. The Mishnah allocates the disputed increment between larger and smaller purchases according to each party’s certainty.
MODEL: Measure the difference as two equal units of variable size. Count the buyer’s increment assuming any required seller oath has been made. Ignore the undisputed base.
-/
namespace Talmud.UncertainSaleDivision
open Catalog

def test (b s : Prop) (d x : Nat) := (s ∧ x=0) ∨ (¬s ∧ ((b ∧ x=2*d) ∨ (¬b ∧ x=d)))

theorem criterion (b s : Prop) (d x : Nat) (h : test b s d x) :
    0<x ∧ x<2*d ↔ ¬b ∧ ¬s ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (b s : Prop) (d x : Nat) (h : test b s d x) (q : 0<d) :
    test (¬b) s d x ↔ s := by
  simp [test] at * <;> grind

end Talmud.UncertainSaleDivision
