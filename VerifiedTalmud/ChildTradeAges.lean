import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 59a:14-15. Rav Yehuda indicates six or seven for a child’s movable goods transactions. The final teaching gives nine or ten, reconciled by differences in acuity.
MODEL: Compare earliest eligible ages from these two examples as individual thresholds. No universal legal age is inferred.
-/
namespace Talmud.ChildTradeAges
open Catalog

def test (v : Person) (early late : Nat) := v=«rav-yehudah-b-yechezkel» ∧ 6≤early ∧ early≤7 ∧ 9≤late ∧ late≤10

theorem criterion (e l : Nat) (h : test «rav-yehudah-b-yechezkel» e l) :
    2≤l-e ∧ l-e≤4 ∧ (l-e=4 ↔ e=6 ∧ l=10) := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    (∀ e l, test «rav-yehudah-b-yechezkel» e l → e≤d ∧ d<l) ↔ d=7 ∨ d=8 := by
  constructor
  · intro h
    have q := h 7 9 (by simp [test])
    omega
  · intro h e l k
    simp [test] at k <;> omega

end Talmud.ChildTradeAges
