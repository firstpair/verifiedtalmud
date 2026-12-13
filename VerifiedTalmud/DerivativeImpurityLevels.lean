import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:8:3. Bar Kappara and Rabbi Yohanan assign different authority to derivative impurity.
MODEL: Count scriptural cases in a comparison containing p primary and d derivative cases. The objection tests for mixed authority, leaving the bracketed wording on prohibitions open.
-/
namespace Talmud.DerivativeImpurityLevels
open Catalog

def test (v : Person) (p d n : Nat) := v=«bar-kappara» ∧ n=p ∨ v=«rabbi-yochanan-b-napacha» ∧ n=p+d

theorem criterion (p d n x : Nat) (h : test «bar-kappara» p d n) (q : test «rabbi-yochanan-b-napacha» p d x) :
    (n=x ↔ d=0) ∧ x-n=d := by
  simp [test,«bar-kappara»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p d n x : Nat) (h : test «bar-kappara» p d n) (q : test «rabbi-yochanan-b-napacha» p d x) :
    0<n ∧ n<x ↔ 0<p ∧ 0<d := by
  simp [test,«bar-kappara»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DerivativeImpurityLevels
