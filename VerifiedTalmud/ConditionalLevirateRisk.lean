import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 83a:13-15. Rabbi Tarfon’s objection is narrowed from direct stipulation to causing a possible obstruction of levirate marriage.
MODEL: Hold the exclusion fixed. Distinguish a forced later marriage from an optional one. The obstruction requires that marriage and subsequent childless death. Treat the same event pattern as possible under either stipulation.
-/
namespace Talmud.ConditionalLevirateRisk
open Catalog

def test (v : Person) (f m d o : Prop) := v=«rabbi-tarfon» ∧ ((f → m) ∧ (o ↔ m ∧ d))

theorem criterion (f m d o : Prop) (_h : test «rabbi-tarfon» f m d o) (q : o) :
    m ∧ d ∧ test «rabbi-tarfon» (¬f) m d o := by
  simp [test] at * <;> grind

theorem boundary (f m d o : Prop) (_h : test «rabbi-tarfon» f m d o) :
    test «rabbi-tarfon» f False d False ↔ ¬f := by
  simp [test] at * <;> grind

end Talmud.ConditionalLevirateRisk
