import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 27b:20-21. Rabbi Yehuda’s loaded camel can set a lower clearance because a rider can stoop.
MODEL: Let l be fixed load height, r upright rider height, d available reduction and c clearance. Model the argument that the reader must reconcile the load measure with passage for both.
-/
namespace Talmud.OverhangDuckAllowance
open Catalog

def test (v : Person) (l r d c : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (l≤c ∧ r≤c+d)

theorem criterion (l r d : Nat) :
    test «rabbi-yehudah-b-ilai» l r d l ↔ r-l≤d := by
  simp [test] at * <;> grind

theorem boundary (l r d c : Nat) (h : test «rabbi-yehudah-b-ilai» l r d c) (q : c<r) :
    test «rabbi-yehudah-b-ilai» l r (r-c) c ∧ 0<r-c ∧ r-c≤d := by
  simp [test] at * <;> grind

end Talmud.OverhangDuckAllowance
