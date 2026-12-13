import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 45b:8-11. Two transmissions of Rav Nahman’s report from Rav differ over the force of designation for seating.
MODEL: For a suitable hardened mass already designated, compare nullification on designation alone against a requirement of mortar coating. Let x designated masses have coating and y lack it. Do not harmonize the reports.
-/
namespace Talmud.SeatLeavenRavReports
open Catalog

def test (v w : Person) (u : Prop) (x y n : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav» ∧ ((u ∧ n=x) ∨ (¬u ∧ n=x+y))

theorem criterion (x y n : Nat) :
    test «rav-nachman-b-yaakov» «rav» True x y n ∧ test «rav-nachman-b-yaakov» «rav» False x y n ↔ y=0 ∧ n=x := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

theorem boundary (x y k n : Nat) (q : k≤y) (h : test «rav-nachman-b-yaakov» «rav» False x y n) :
    test «rav-nachman-b-yaakov» «rav» True (x+k) (y-k) n ↔ k=y := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

end Talmud.SeatLeavenRavReports
