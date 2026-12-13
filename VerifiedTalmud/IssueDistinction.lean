import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 4:1:5. Rabbi Tanḥuma contrasts any offspring in one passage with qualifying offspring in the other.
MODEL: Use two classes of offspring to compare the scope of the expressions alone, not to decide either proceeding.
-/
namespace Talmud.IssueDistinction
open Catalog

def test (v : Person) (strict : Prop) (qualifying other : Nat) := v=«rabbi-tanhuma-b-abba» ∧ ((strict ∧ 0<qualifying) ∨ (¬strict ∧ 0<qualifying+other))

theorem separate (q x : Nat) :
    (test «rabbi-tanhuma-b-abba» False q x ∧ ¬test «rabbi-tanhuma-b-abba» True q x) ↔ q=0 ∧ 0<x := by
  simp [test] at * <;> omega

theorem preserve (q x a b : Nat) (h : test «rabbi-tanhuma-b-abba» False q x) :
    (test «rabbi-tanhuma-b-abba» False (q+a) (x+b) ∧ ¬test «rabbi-tanhuma-b-abba» True (q+a) (x+b)) ↔ q=0 ∧ a=0 := by
  simp [test] at * <;> omega

end Talmud.IssueDistinction
