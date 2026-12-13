import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 93b:1. Rav Ashi cites Rabbi Eliezer’s ability-to-stand test for dispensable assistance.
MODEL: Compare required support to independent capacity and supplementary support in a linear abstraction.
-/
namespace Talmud.AssistanceRemovalTest
open Catalog

def test (v w : Person) (n c a : Nat) := v=«rav-ashi» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (c<n ∧ n≤c+a)

theorem criterion (n c a : Nat) :
    test «rav-ashi» «rabbi-eliezer-b-hyrcanus» n c a ↔ c<n ∧ n-c≤a := by
  simp [test,«rav-ashi»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (n c a : Nat) (q : test «rav-ashi» «rabbi-eliezer-b-hyrcanus» n c a) :
    ¬test «rav-ashi» «rabbi-eliezer-b-hyrcanus» n (c+a) 0 ∧ 0<a ∧ n-c≤a := by
  simp [test,«rav-ashi»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.AssistanceRemovalTest
