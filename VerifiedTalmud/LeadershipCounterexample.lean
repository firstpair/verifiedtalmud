import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 36a:13. The objection concerning Huna bar Natan is answered by his deference to Rav Ashi.
MODEL: Test the proposed counterexample by requiring both scholarly eminence and independent authority. Treat deference to Rav Ashi here as defeating independence.
-/
namespace Talmud.LeadershipCounterexample
open Catalog

def test (v : Person) (scholar independent defers : Prop) := v=«rav-ashi» ∧ scholar ∧ independent ∧ ¬defers

theorem criterion (s i d : Prop) :
    test «rav-ashi» s i False ∧ ¬test «rav-ashi» s i d ↔ s ∧ i ∧ d := by
  simp [test] at * <;> grind

theorem boundary (s i d : Prop) :
    (test «rav-ashi» True i d ∨ test «rav-ashi» s True d) ∧ ¬test «rav-ashi» s i d ↔ ¬d ∧ ¬(s ↔ i) := by
  simp [test] at * <;> grind

end Talmud.LeadershipCounterexample
