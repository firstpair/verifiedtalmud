import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 6:8:8. Hezekiah’s six acts are split equally between those approved and disapproved.
MODEL: Choose distinct acts without replacement. Let a and d count each kind among n selected. The arithmetic concerns the transmitted verdicts rather than contemporary approval.
-/
namespace Talmud.HezekiahMixedSelection
open Catalog

def test (v : Person) (a d n : Nat) := v=«hezekiah» ∧ (a≤3 ∧ d≤3 ∧ a+d=n)

theorem criterion (a d n : Nat) (h : test «hezekiah» a d n) :
    (4≤n → 0<a ∧ 0<d) ∧ (n=5 → a=2 ∨ d=2) := by
  simp [test] at * <;> omega

theorem boundary (a d n : Nat) (h : test «hezekiah» a d n) :
    test «hezekiah» (3-a) (3-d) (6-n) ∧ (a>d ↔ 3-a<3-d) := by
  simp [test] at * <;> omega

end Talmud.HezekiahMixedSelection
