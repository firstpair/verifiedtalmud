import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 2b:21-22. Rabbi Yehoshua ben Levi extends city treatment to adjacent or visible settlements.
MODEL: Use the reported one-mil comparison for adjacency alone. The identity of the transmitter of the distance remains open. Measure distance and the mil in common units.
-/
namespace Talmud.CityVicinityAlternatives
open Catalog

def test (v : Person) (s : Prop) (d m : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (d≤m ∨ s)

theorem criterion (s d : Prop) (x m : Nat) :
    test «rabbi-yehoshua-b-levi» s x m ∧ ¬test «rabbi-yehoshua-b-levi» d x m ↔ m<x ∧ s ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (x m k : Nat) (q : test «rabbi-yehoshua-b-levi» s x m) :
    test «rabbi-yehoshua-b-levi» s (x+k) m ↔ s ∨ k≤m-x := by
  by_cases j : s <;> simp [test,j] at * <;> omega

end Talmud.CityVicinityAlternatives
