import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 40b:6-9. Rav credits Binyamin the shepherd with the first blessing after the divine name is supplied.
MODEL: Fix the cited Aramaic formula and count the other distinct blessings recited among the required three. Do not credit the first when the name is omitted.
-/
namespace Talmud.ShepherdBlessingCompletion
open Catalog

def test (v : Person) (n : Prop) (r : Nat) := v=«rav» ∧ (r≤2 ∧ (n ∧ 3≤r+1 ∨ ¬n ∧ 3≤r))

theorem criterion (n : Prop) (r : Nat) :
    test «rav» n r ↔ n ∧ r=2 := by
  simp [test] at * <;> grind

theorem boundary (n : Prop) (r : Nat) (h : r≤2) :
    test «rav» n (r+(2-r)) ∧ (∀ k : Nat, k<2-r → ¬test «rav» n (r+k)) ↔ n := by
  simp [test] at * <;> grind

end Talmud.ShepherdBlessingCompletion
