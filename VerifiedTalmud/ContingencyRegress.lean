import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:27. Rabbi Yose objects to Rabbi Yehuda’s conditional provision by allowing repeated losses.
MODEL: Test only the regress argument. A first provision and n alternatives cover x successive losses while a candidate remains. No probabilities or actual arrangements are asserted.
-/
namespace Talmud.ContingencyRegress
open Catalog

def test (v w : Person) (n x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-yose-b-chalafta» ∧ (x<n+1)

theorem criterion (n x : Nat) (h : test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» n x) :
    test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» (n+1) (x+1) ∧ (¬test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» n (x+1) ↔ x=n) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n m k : Nat) (h : ¬test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» n k) (r : test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» m k) :
    n<k ∧ k≤m ∧ ¬test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» m (m+1) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ContingencyRegress
