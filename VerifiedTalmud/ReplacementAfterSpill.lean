import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:7:5. Rabbi Elazar discusses replacement after partial performance when blood spills.
MODEL: Restrict to partial performance without a designation of invalidity. Identify a proper nonempty portion of a fixed total and exclude the disputed invalidation cases. No choice of resumption rule is assumed.
-/
namespace Talmud.ReplacementAfterSpill
open Catalog

def test (v : Person) (s p : Prop) (a n : Nat) := v=«rabbi-elazar-b-pedat» ∧ (s ∧ ¬p ∧ 0<a ∧ a<n)

theorem criterion (s p : Prop) (a n : Nat) (h : test «rabbi-elazar-b-pedat» s p a n) :
    test «rabbi-elazar-b-pedat» s p (n-a) n ∧ 2≤n := by
  simp [test] at * <;> grind

theorem boundary (s p : Prop) (a n k : Nat) (h : test «rabbi-elazar-b-pedat» s p a n) :
    test «rabbi-elazar-b-pedat» s p (a+k) n ↔ k<n-a := by
  simp [test] at * <;> grind

end Talmud.ReplacementAfterSpill
