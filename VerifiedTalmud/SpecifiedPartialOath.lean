import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 22b:10-11. Reish Lakish contrasts the explicit partial measure with the unspecified oath under Rabbi Akiva.
MODEL: Restrict to a positive amount below the ordinary olive threshold and compare explicit specification with an unqualified oath. Let a select Rabbi Akiva’s any-amount premise.
-/
namespace Talmud.SpecifiedPartialOath
open Catalog

def test (v w : Person) (e a : Prop) (n x : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-akiva» ∧ (0<n ∧ n<x ∧ (e ∨ a))

theorem criterion (e : Prop) (n x : Nat) :
    (test «rabbi-shimon-b-lakish» «rabbi-akiva» e True n x ∧ ¬test «rabbi-shimon-b-lakish» «rabbi-akiva» e False n x) ↔ ¬e ∧ 0<n ∧ n<x := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem boundary (e a : Prop) (n x k : Nat) (q : test «rabbi-shimon-b-lakish» «rabbi-akiva» e a n x) :
    test «rabbi-shimon-b-lakish» «rabbi-akiva» e a (n+k) x ↔ k<x-n := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

end Talmud.SpecifiedPartialOath
